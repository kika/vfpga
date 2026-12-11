/-
Build-time production of the certificate for a bitstream:

- the bitstream witness for `BitCheck.decode` (`Bitstream.lean`);
- the routing excerpt for `RouteCheck.routing`: the router from
  `RouteCheck.lean` runs here as compiled code with lookups that read the
  X-Ray database and record every answer; the excerpt is exactly the
  recorded answers. Names are interned with one table for both parts.

Trusted: that each recorded answer is what the database says (read here
with the same loaders as `Route.lean`). Not trusted: that the excerpt is
complete; the kernel re-runs the router on it, and a missing entry makes
that fail.
-/
import Lean
import Std.Data.HashMap
import VeryFPGA.Bitstream
import VeryFPGA.RouteCheck
import VeryFPGA.PhysCheck

open Lean

namespace VeryFPGA.RouteExcerpt

open RouteCheck

/-- What `load_bit_cert` produces. -/
structure Cert where
  bits : BitCheck.Witness
  excerpt : Excerpt
  deriving Repr, Inhabited, Lean.ToExpr

/-- Recorded answers, by lookup. -/
structure Records where
  tiles : IO.Ref (Std.HashMap Nat (Nat × Int × Int))
  coords : IO.Ref (Std.HashMap Nat (Option Nat))
  wires : IO.Ref (Std.HashMap Nat WireInfo)
  sites : IO.Ref (Std.HashMap Nat (List SiteInfo))
  pips : IO.Ref (Std.HashMap Nat (NTrie (List Nat)))
  globals : IO.Ref (Std.HashMap Nat (List SiteGlobal))

def name (d : Bitstream.Dict) (i : Nat) : IO String := do
  match (← d.names)[i]? with
  | some s => pure s
  | none => throw (IO.userError s!"no name with id {i}")

def tileIO (db : Route.Db) (d : Bitstream.Dict) (r : Records) (t : Nat) : IO (Nat × Int × Int) := do
  let (ty, x, y) ← db.typeOf (← name d t)
  let v := (← d.intern ty, x, y)
  r.tiles.modify (·.insert t v)
  pure v

def coordIO (db : Route.Db) (d : Bitstream.Dict) (r : Records) (k : Nat) : IO (Option Nat) := do
  let x : Int := k / 2 ^ 20
  let y : Int := k % 2 ^ 20
  let v ← match db.coord.get? (x, y) with
    | some t => pure (some (← d.intern t))
    | none => pure none
  r.coords.modify (·.insert k v)
  pure v

def wireIO (db : Route.Db) (d : Bitstream.Dict) (r : Records) (k : Nat) : IO WireInfo := do
  let ty ← name d (k / 2 ^ 20)
  let w ← name d (k % 2 ^ 20)
  let joins ← (db.joins.getD (ty, w) []).mapM fun (dx, dy, ty', w') => do
    pure (dx, dy, ← d.intern ty', ← d.intern w')
  let tt ← db.tileType ty
  let mut pins := []
  for (s, si) in tt.sites.zipIdx do
    for (pin, pw) in s.pins do
      if pw == some w then
        pins := (si, ← d.intern pin, (← db.siteDir s.siteType pin) == "OUT") :: pins
  let pp ← db.ppipsOf ty
  let ppips ← (pp.filter fun (dst, _, kind) => dst == w && (kind == "always" || kind == "default")).mapM
    fun (_, src, kind) => do pure (← d.intern src, if kind == "always" then 1 else 2)
  let v : WireInfo := { joins, pins := pins.reverse, ppips }
  r.wires.modify (·.insert k v)
  pure v

def sitesIO (db : Route.Db) (d : Bitstream.Dict) (r : Records) (tyId : Nat) : IO (List SiteInfo) := do
  let tt ← db.tileType (← name d tyId)
  let v ← tt.sites.mapM fun s => do
    let inputs ← s.pins.filterMapM fun (pin, pw) => do
      if (← db.siteDir s.siteType pin) == "IN" then
        pure (some (← d.intern pin, ← pw.mapM d.intern))
      else pure none
    pure ({ name := ← d.intern s.name, siteType := ← d.intern s.siteType, x := s.x, y := s.y,
            inputs } : SiteInfo)
  r.sites.modify (·.insert tyId v)
  pure v

/-- The complete PIP and pseudo-PIP table of a tile type, by destination. -/
def pipsIO (db : Route.Db) (d : Bitstream.Dict) (r : Records) (tyId : Nat) : IO (NTrie (List Nat)) := do
  let ty ← name d tyId
  let tt ← db.tileType ty
  let mut pairs : List (String × String) := []
  for (dst, src, directional) in tt.pips do
    pairs := (dst, src) :: pairs
    unless directional do pairs := (src, dst) :: pairs
  for (dst, src, _) in ← db.ppipsOf ty do
    pairs := (dst, src) :: pairs
  let ids ← pairs.mapM fun (a, b) => do pure (← d.intern a, ← d.intern b)
  let dsts := (ids.map (·.1)).eraseDups
  let v := NTrie.ofList (dsts.map fun dst => (dst, (ids.filter (·.1 == dst)).map (·.2)))
  r.pips.modify (·.insert tyId v)
  pure v

/-- Global sites of a tile (`tilegrid.json`), names split, with package
pins (`package_pins.csv`). -/
def globalsIO (grid : Json) (pinOf : Std.HashMap String String) (d : Bitstream.Dict)
    (r : Records) (t : Nat) : IO (List SiteGlobal) := do
  let tj ← IO.ofExcept (grid.getObjVal? (← name d t))
  let kv ← match tj.getObjVal? "sites" with
    | .ok (.obj kv) => pure kv.toList
    | _ => pure []
  let v ← kv.mapM fun (g, ty) => do
    let some (pre, gx, gy) := Phys.parseSiteName g
      | throw (IO.userError s!"cannot parse site name {g}")
    pure ({ name := g, pre, gx, gy, siteType := ← d.intern (← IO.ofExcept ty.getStr?),
            packagePin := pinOf.get? g } : SiteGlobal)
  r.globals.modify (·.insert t v)
  pure v

/-- A lookup that reads the database and records each answer. Pure
functions over `IO` via `unsafeBaseIO`, used only at build time: a failed
read answers `none`, which makes the router fail. -/
unsafe def recording (db : Route.Db) (grid : Json) (pinOf : Std.HashMap String String)
    (d : Bitstream.Dict) (r : Records) : Lookup :=
  let run {α : Type} (act : IO α) : Option α :=
    match unsafeBaseIO act.toBaseIO with
    | .ok a => some a
    | .error _ => none
  { name := fun i => run (name d i)
    tile := fun t => run (tileIO db d r t)
    coord := fun k => run (coordIO db d r k)
    wire := fun k => run (wireIO db d r k)
    sites := fun ty => run (sitesIO db d r ty)
    pips := fun ty => run (pipsIO db d r ty)
    globals := fun t => run (globalsIO grid pinOf d r t) }

/-- Build the certificate for the bitstream at `path`. -/
unsafe def build (root device part path : String) : IO Cert := do
  let d ← Bitstream.Dict.new
  let (w, _) ← Bitstream.decode root device part path d
  let some (_, sfs, tiles) := BitCheck.decodeAll w
    | throw (IO.userError "bitstream decode failed")
  let (grid, coord) ← Route.loadGrid root device
  let joins ← Route.loadJoins root device
  let db : Route.Db := { grid, coord, joins, root, tileTypes := ← IO.mkRef {},
                         siteDirs := ← IO.mkRef {}, ppips := ← IO.mkRef {} }
  let r : Records := { tiles := ← IO.mkRef {}, coords := ← IO.mkRef {}, wires := ← IO.mkRef {},
                       sites := ← IO.mkRef {}, pips := ← IO.mkRef {}, globals := ← IO.mkRef {} }
  let grid ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{root}/{device}/tilegrid.json"))
  let pinText ← IO.FS.readFile s!"{root}/{part}/package_pins.csv"
  let pinOf : Std.HashMap String String := (pinText.splitOn "\n").foldl (fun m l =>
    match l.splitOn "," with
    | pin :: _ :: site :: _ => if pin == "pin" then m else m.insert site pin
    | _ => m) {}
  let L := recording db grid pinOf d r
  let some rt := routeIds L tiles sfs
    | throw (IO.userError "routing check failed on the database")
  let some _ := PhysCheck.build L rt sfs
    | throw (IO.userError "site grouping failed on the database")
  let names := (← d.names).toList.zipIdx.map fun (s, i) => (i, s)
  let excerpt : Excerpt :=
    { names := NTrie.ofList names
      tiles := NTrie.ofList (← r.tiles.get).toList
      coords := NTrie.ofList (← r.coords.get).toList
      wires := NTrie.ofList (← r.wires.get).toList
      sites := NTrie.ofList (← r.sites.get).toList
      pips := NTrie.ofList (← r.pips.get).toList
      globals := NTrie.ofList (← r.globals.get).toList }
  pure { bits := w, excerpt }

end VeryFPGA.RouteExcerpt

namespace VeryFPGA

open Lean Elab Command in
/-- `load_bit_cert foo from "design.bit" xray "<family>" "<die>" "<part>"`
builds the certificate of a bitstream at build time and defines, all
without compiled code (only the kernel reads them):

- `foo : RouteExcerpt.Cert`: the bitstream witness and the database excerpt;
- `foo.decoded`: the decoded features, also as `SiteFeat`s, and the tiles
  with features, with `foo.decoded_eq : BitCheck.decodeAll foo.bits = some
  foo.decoded`;
- `foo.route`: the routing by ids, with `foo.route_eq : RouteCheck.routeIds
  foo.excerpt.lookup foo.decoded.2.2 foo.decoded.2.1 = some foo.route`;
- `foo.phys : Phys.PhysDesign`, with `foo.phys_eq : PhysCheck.build
  foo.excerpt.lookup foo.route foo.decoded.2.1 = some foo.phys`.

The kernel evaluates the decoder, the router and the grouping on the
certificate. Decode and routing are checked in parts, each its own theorem
proved by `Eq.refl` (as one theorem each they ran out of memory for the
ctrlblink bitstream; the kernel frees most of its memory between
theorems):
- decode: `foo.bits_ok` (all set bits), and per tile `i` of the witness
  `foo.tileDec_i_eq : tileCheck foo.bits foo.tile_i = some foo.tileDec_i`;
  `foo.assemble_eq`; `decoded_eq` follows by `BitCheck.decodeAll_eq` and
  `BitCheck.mapM_cons_some`, with no further evaluation;
- routing: `foo.enabled_eq`, `foo.en_eq`, per tile with features
  `foo.traces_i_eq`, `foo.finish_eq`; `route_eq` by `RouteCheck.routeIds_eq`.
Nothing computed here is trusted except the certificate's copied database
entries. The build stops if parsing, decoding, routing or grouping fails.
Use with `set_option Elab.async false`, so that the parts are checked one
after another and not all at once. -/
elab "load_bit_cert " id:ident " from " path:str " xray " fam:str dev:str part:str :
    command => do
  let some dbRoot ← IO.getEnv "PRJXRAY_DB_DIR"
    | throwError "load_bit_cert: PRJXRAY_DB_DIR is not set (load .envrc: run `direnv allow` in the repository)"
  let root := s!"{dbRoot}/{fam.getString}"
  let c ← try unsafe RouteExcerpt.build root dev.getString part.getString path.getString
    catch e => throwError "bitstream rejected: {e.toMessageData}"
  let w := c.bits
  let L := c.excerpt.lookup
  let some dec := BitCheck.decodeAll w
    | throwError "bitstream rejected: decode failed"
  let some perTile := w.tiles.mapM (BitCheck.tileCheck w)
    | throwError "bitstream rejected: decode failed"
  let some enabled := RouteCheck.enabledPips L (RouteCheck.featIds dec.2.1)
    | throwError "bitstream rejected: routing failed"
  let en := RouteCheck.enTrie enabled
  let some rss := dec.2.2.mapM (RouteCheck.tileTraces L en)
    | throwError "bitstream rejected: routing failed"
  let some rt := RouteCheck.routeIds L dec.2.2 dec.2.1
    | throwError "bitstream rejected: routing failed"
  let some ph := PhysCheck.build L rt dec.2.1
    | throwError "bitstream rejected: site grouping failed"
  let name := (← getCurrNamespace) ++ id.getId
  let z := Level.zero
  let one := Level.succ Level.zero
  let certE := mkConst name
  let decT := toTypeExpr (List XRay.Feature × List BitCheck.SiteFeat × List Nat)
  let rtT := mkConst ``RouteCheck.Result
  let phT := mkConst ``Phys.PhysDesign
  let decE := mkConst (name ++ `decoded)
  let opt (t : Expr) := mkApp (mkConst ``Option [z]) t
  let some_ (t v : Expr) := mkApp2 (mkConst ``Option.some [z]) t v
  let eqE (t a b : Expr) := mkApp3 (mkConst ``Eq [one]) t a b
  let defn (n : Name) (t v : Expr) : Declaration := .defnDecl {
    name := n, levelParams := [], type := t, value := v, hints := .regular 0, safety := .safe }
  let thm (n : Name) (t v : Expr) : Declaration := .thmDecl {
    name := n, levelParams := [], type := t, value := v }
  -- `lhs = some rhs`, by evaluation
  let eqThm (n : Name) (t lhs rhs : Expr) : Declaration :=
    thm n (eqE (opt t) lhs (some_ t rhs)) (mkApp2 (mkConst ``Eq.refl [one]) (opt t) lhs)
  let listE (ty : Expr) (xs : List Expr) : Expr :=
    xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [z]) ty x acc) (mkApp (mkConst ``List.nil [z]) ty)
  -- a proof of `l.mapM f = some bs` from per-element proofs `f a_i = some b_i`
  let chain (α β f : Expr) (parts : List (Expr × Expr × Expr)) : Expr :=
    let base := mkApp2 (mkConst ``Eq.refl [one]) (opt (mkApp (mkConst ``List [z]) β))
      (some_ (mkApp (mkConst ``List [z]) β) (mkApp (mkConst ``List.nil [z]) β))
    (parts.foldr (fun (a, b, h) (l, bs, pf) =>
      (mkApp3 (mkConst ``List.cons [z]) α a l, mkApp3 (mkConst ``List.cons [z]) β b bs,
       mkAppN (mkConst ``BitCheck.mapM_cons_some) #[α, β, f, a, l, b, bs, h, pf]))
      (mkApp (mkConst ``List.nil [z]) α, mkApp (mkConst ``List.nil [z]) β, base)).2.2
  -- projections of `decoded`
  let F := toTypeExpr (List XRay.Feature)
  let S := toTypeExpr (List BitCheck.SiteFeat)
  let Tl := toTypeExpr (List Nat)
  let ST := toTypeExpr (List BitCheck.SiteFeat × List Nat)
  let dec2 := mkApp3 (mkConst ``Prod.snd [z, z]) F ST decE
  let tilesE := mkApp3 (mkConst ``Prod.snd [z, z]) S Tl dec2
  let sfsE := mkApp3 (mkConst ``Prod.fst [z, z]) S Tl dec2
  let lookupE := mkApp (mkConst ``RouteCheck.Excerpt.lookup)
    (mkApp (mkConst ``RouteExcerpt.Cert.excerpt) certE)
  let wE := mkApp (mkConst ``RouteExcerpt.Cert.bits) certE
  -- the witness with each tile its own constant
  let tileT := mkConst ``BitCheck.TileLayout
  let tileNames := (List.range w.tiles.length).map fun i => name ++ Name.mkSimple s!"tile_{i}"
  let witnessE := mkApp3 (mkConst ``BitCheck.Witness.mk) (toExpr w.setBits)
    (listE tileT (tileNames.map mkConst)) (toExpr w.segbits)
  let certV := mkApp2 (mkConst ``RouteExcerpt.Cert.mk) witnessE (toExpr c.excerpt)
  -- decode parts
  let tdT := toTypeExpr (Nat × List BitCheck.SiteFeat)
  let tdName (i : Nat) := name ++ Name.mkSimple s!"tileDec_{i}"
  let fDec := mkApp (mkConst ``BitCheck.tileCheck) wE
  let perTileE := listE tdT ((List.range perTile.length).map (mkConst ∘ tdName))
  -- routing parts
  let trT := toTypeExpr (List RouteCheck.Traced)
  let trName (i : Nat) := name ++ Name.mkSimple s!"traces_{i}"
  let pipsT := toTypeExpr (List RouteCheck.PipId)
  let enT := toTypeExpr (RouteCheck.NTrie (List Nat))
  let fRt := mkApp2 (mkConst ``RouteCheck.tileTraces) lookupE (mkConst (name ++ `en))
  let rssE := listE trT ((List.range rss.length).map (mkConst ∘ trName))
  liftCoreM do
    for (t, n) in w.tiles.zip tileNames do
      addDecl <| defn n tileT (toExpr t)
    addDecl <| defn name (mkConst ``RouteExcerpt.Cert) certV
    addDecl <| defn (name ++ `decoded) decT (toExpr dec)
    addDecl <| defn (name ++ `route) rtT (toExpr rt)
    addDecl <| defn (name ++ `phys) phT (toExpr ph)
    for n in [name, name ++ `decoded, name ++ `route, name ++ `phys] do
      enableRealizationsForConst n
    -- the decoder, in parts
    addDecl <| thm (name ++ `bits_ok)
      (eqE (mkConst ``Bool) (mkApp (mkConst ``BitCheck.bitsOk) wE) (mkConst ``Bool.true))
      (mkApp2 (mkConst ``Eq.refl [one]) (mkConst ``Bool) (mkConst ``Bool.true))
    for (i, td) in (List.range perTile.length).zip perTile do
      addDecl <| defn (tdName i) tdT (toExpr td)
      addDecl <| eqThm (tdName i ++ `eq) tdT (mkApp fDec (mkConst (tileNames[i]!))) (mkConst (tdName i))
    addDecl <| thm (name ++ `assemble_eq)
      (eqE decT (mkApp (mkConst ``BitCheck.assemble) perTileE) decE)
      (mkApp2 (mkConst ``Eq.refl [one]) decT decE)
    let hmDec := chain tileT tdT fDec ((List.range perTile.length).map fun i =>
      (mkConst (tileNames[i]!), mkConst (tdName i), mkConst (tdName i ++ `eq)))
    let decAll := mkApp (mkConst ``BitCheck.decodeAll) wE
    -- `decodeAll w = some (assemble perTile)`, then `assemble perTile = decoded`
    let step1 := mkAppN (mkConst ``BitCheck.decodeAll_eq) #[wE, perTileE, mkConst (name ++ `bits_ok), hmDec]
    let step2 := mkApp6 (mkConst ``congrArg [one, one]) decT (opt decT) (mkApp (mkConst ``BitCheck.assemble) perTileE)
      decE (mkApp (mkConst ``Option.some [z]) decT) (mkConst (name ++ `assemble_eq))
    addDecl <| thm (name ++ `decoded_eq) (eqE (opt decT) decAll (some_ decT decE))
      (mkApp6 (mkConst ``Eq.trans [one]) (opt decT) decAll
        (some_ decT (mkApp (mkConst ``BitCheck.assemble) perTileE)) (some_ decT decE) step1 step2)
    -- the router, in parts
    addDecl <| defn (name ++ `enabled) pipsT (toExpr enabled)
    addDecl <| eqThm (name ++ `enabled_eq) pipsT
      (mkApp2 (mkConst ``RouteCheck.enabledPips) lookupE (mkApp (mkConst ``RouteCheck.featIds) sfsE))
      (mkConst (name ++ `enabled))
    addDecl <| defn (name ++ `en) enT (toExpr en)
    addDecl <| thm (name ++ `en_eq)
      (eqE enT (mkApp (mkConst ``RouteCheck.enTrie) (mkConst (name ++ `enabled))) (mkConst (name ++ `en)))
      (mkApp2 (mkConst ``Eq.refl [one]) enT (mkConst (name ++ `en)))
    for (i, (t, tr)) in (List.range rss.length).zip (dec.2.2.zip rss) do
      addDecl <| defn (trName i) trT (toExpr tr)
      addDecl <| eqThm (trName i ++ `eq) trT (mkApp fRt (toExpr t)) (mkConst (trName i))
    addDecl <| eqThm (name ++ `finish_eq) rtT
      (mkApp2 (mkConst ``RouteCheck.finish) (mkConst (name ++ `enabled))
        (mkApp2 (mkConst ``List.flatten [z]) (toTypeExpr RouteCheck.Traced) rssE))
      (mkConst (name ++ `route))
    let hmRt := chain (mkConst ``Nat) trT fRt ((List.range rss.length).zip dec.2.2 |>.map fun (i, t) =>
      (toExpr t, mkConst (trName i), mkConst (trName i ++ `eq)))
    addDecl <| thm (name ++ `route_eq)
      (eqE (opt rtT) (mkApp3 (mkConst ``RouteCheck.routeIds) lookupE tilesE sfsE)
        (some_ rtT (mkConst (name ++ `route))))
      (mkAppN (mkConst ``RouteCheck.routeIds_eq) #[lookupE, tilesE, sfsE, mkConst (name ++ `enabled),
        mkConst (name ++ `en), rssE, mkConst (name ++ `route), mkConst (name ++ `enabled_eq),
        mkConst (name ++ `en_eq), hmRt, mkConst (name ++ `finish_eq)])
    -- the kernel groups the design into sites
    addDecl <| eqThm (name ++ `phys_eq) phT
      (mkApp3 (mkConst ``PhysCheck.build) lookupE (mkConst (name ++ `route)) sfsE)
      (mkConst (name ++ `phys))

end VeryFPGA
