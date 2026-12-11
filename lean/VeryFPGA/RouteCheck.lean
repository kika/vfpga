/-
Physical wiring of a routed design, as definitions the Lean kernel
evaluates. A port of `Route.lean` (see there for the X-Ray model and
the rules) working on an `Excerpt` of the X-Ray database instead of the
files.

The excerpt is produced at build time (`Bitstream.lean`): it copies, for
every tile, tile type, grid coordinate and wire the router reads, the
corresponding database entries. Names are replaced by numbers (an
interning table maps them back). Every lookup returns `Option`, and a
missing entry makes the router fail rather than read as "no entries"; so
the kernel itself checks that the excerpt covers everything the routing
reads. What stays trusted is that each copied entry is the database's.

Written for the kernel: structural recursion (with explicit step budgets
for the searches), `Nat` keys, binary tries for lookups.
-/
import VeryFPGA.Route
import VeryFPGA.BitCheck

namespace VeryFPGA.RouteCheck

/-! ### Number-keyed tries -/

/-- A binary trie keyed by `Nat`: at each node, key 0 selects the node's
value, an even key goes left with half the key, an odd one right. -/
inductive NTrie (α : Type) where
  | leaf
  | node (v : Option α) (l r : NTrie α)
  deriving Repr, Inhabited, Lean.ToExpr

def NTrie.find? {α : Type} : NTrie α → Nat → Option α
  | .leaf, _ => none
  | .node v l r, k => if k == 0 then v else if k % 2 == 0 then l.find? (k / 2) else r.find? (k / 2)

/-- Insert, with `fuel` bounding the key's bit length (64 covers every key
used here; a longer key is not inserted, so a later lookup fails safely).
Structural recursion on `fuel`, so that the kernel can evaluate it. -/
def NTrie.insertF {α : Type} : Nat → NTrie α → Nat → α → NTrie α
  | 0, t, _, _ => t
  | f + 1, t, k, a =>
    let (v, l, r) := match t with
      | .leaf => (none, .leaf, .leaf)
      | .node v l r => (v, l, r)
    if k == 0 then .node (some a) l r
    else if k % 2 == 0 then .node v (NTrie.insertF f l (k / 2) a) r
    else .node v l (NTrie.insertF f r (k / 2) a)

def NTrie.insert {α : Type} (t : NTrie α) (k : Nat) (a : α) : NTrie α := NTrie.insertF 64 t k a

def NTrie.ofList {α : Type} (xs : List (Nat × α)) : NTrie α :=
  xs.foldl (fun t (k, a) => t.insert k a) .leaf

/-- Pair keys: both ids below 2^20. -/
def key2 (a b : Nat) : Nat := a * 2 ^ 20 + b

/-- Group `(key, value)` pairs by key, in one pass (`eraseDups` and one
`filter` per key would take time quadratic in the number of pairs, too
much for the kernel on the ctrlblink bitstream). -/
def NTrie.group (xs : List (Nat × Nat)) : NTrie (List Nat) :=
  xs.foldl (fun t (k, v) => t.insert k (v :: (t.find? k).getD [])) .leaf

/-! ### The excerpt -/

/-- Everything about one wire of one tile type. -/
structure WireInfo where
  /-- `tileconn.json` joins: `(dx, dy, tile type, wire)`. -/
  joins : List (Int × Int × Nat × Nat)
  /-- site pins on this wire, as `(site index, pin id, is output)`. -/
  pins : List (Nat × Nat × Bool)
  /-- pseudo-PIPs into this wire: `(source wire, kind)`, kind 1 = always,
  2 = default (`ppips_*.db`). -/
  ppips : List (Nat × Nat)
  deriving Repr, Inhabited, Lean.ToExpr

/-- One site of a tile type: name, site type, coordinates, and its input
pins as `(pin id, wire)` (`none`: no wire). -/
structure SiteInfo where
  name : Nat
  siteType : Nat
  x : Nat
  y : Nat
  inputs : List (Nat × Option Nat)
  deriving Repr, Inhabited, Lean.ToExpr

/-- A site's global name from `tilegrid.json`, split at copy time
(`IOB_X0Y26` -> prefix `IOB`, 0, 26), with its site type and package pin
(`package_pins.csv`), for the site grouping (`PhysCheck.lean`). -/
structure SiteGlobal where
  name : String
  pre : String
  gx : Nat
  gy : Nat
  siteType : Nat
  packagePin : Option String
  deriving Repr, Inhabited, Lean.ToExpr

structure Excerpt where
  /-- id -> name, for the result. -/
  names : NTrie String
  /-- tile id -> (tile type id, grid x, grid y). -/
  tiles : NTrie (Nat × Int × Int)
  /-- grid coordinate key (`key2` of x, y) -> the tile there, if any. -/
  coords : NTrie (Option Nat)
  /-- `key2` of (tile type, wire) -> wire information. -/
  wires : NTrie WireInfo
  /-- tile type -> its sites. -/
  sites : NTrie (List SiteInfo)
  /-- tile type -> (dst wire -> source wires of every PIP and pseudo-PIP),
  complete for the type: used to tell PIP features from site features. -/
  pips : NTrie (NTrie (List Nat))
  /-- tile id -> the global sites of the tile. -/
  globals : NTrie (List SiteGlobal)
  deriving Repr, Inhabited, Lean.ToExpr

/-- The lookups the router uses. For the kernel they read an `Excerpt`
(`Excerpt.lookup`); at build time the same router runs compiled with
lookups that read the database and record what was asked, which is how the
excerpt is made (`RouteExcerpt.lean`). -/
structure Lookup where
  name : Nat → Option String
  tile : Nat → Option (Nat × Int × Int)
  coord : Nat → Option (Option Nat)
  wire : Nat → Option WireInfo
  sites : Nat → Option (List SiteInfo)
  pips : Nat → Option (NTrie (List Nat))
  globals : Nat → Option (List SiteGlobal)

def Excerpt.lookup (e : Excerpt) : Lookup :=
  { name := e.names.find?, tile := e.tiles.find?, coord := e.coords.find?,
    wire := e.wires.find?, sites := e.sites.find?, pips := e.pips.find?,
    globals := e.globals.find? }

/-- An enabled PIP: tile, destination wire, source wire. -/
abbrev PipId := Nat × Nat × Nat

/-- A site pin by ids: tile, site index in the tile type, pin. -/
abbrev PinId := Nat × Nat × Nat

/-! ### Nodes -/

/-- All wires joined to the wires in `todo` (breadth first; `seen` are
those already collected). `fuel` bounds the number of wires visited. -/
def nodeOf (e : Lookup) : Nat → List (Nat × Nat) → List (Nat × Nat) → Option (List (Nat × Nat))
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | f + 1, (t, w) :: rest, seen =>
    if seen.contains (t, w) then nodeOf e f rest seen
    else do
      let (ty, x, y) ← e.tile t
      let wi ← e.wire (key2 ty w)
      let next ← wi.joins.filterMapM fun (dx, dy, ty', w') => do
        match ← e.coord (key2 (x + dx).toNat (y + dy).toNat) with
        | some t' =>
          let (tty, _, _) ← e.tile t'
          pure (if tty == ty' && 0 ≤ x + dx && 0 ≤ y + dy then some (t', w') else none)
        | none => pure none
      nodeOf e f (rest ++ next) ((t, w) :: seen)

/-! ### Drivers -/

/-- One way a node can be driven. -/
inductive Drive where
  | site (p : PinId)
  | pip (p : PipId)
  deriving Repr, Inhabited, BEq

/-- Route-through: `src -> dst` from an input-pin wire to an output-pin wire
of the same site. -/
def isRouteThrough (e : Lookup) (ty src dst : Nat) : Option Bool := do
  let ws ← e.wire (key2 ty src)
  let wd ← e.wire (key2 ty dst)
  pure (ws.pins.any fun (s, _, out) => !out && wd.pins.any fun (s', _, out') => out' && s == s')

/-- Drivers of wire `(t, w)`: enabled PIPs and `always` pseudo-PIPs into
it; if none, its `default` pseudo-PIP. `en` maps `key2 tile wire` to the
sources of enabled PIPs. -/
def wireDrivers (e : Lookup) (en : NTrie (List Nat)) (t w : Nat) : Option (List PipId) := do
  let (ty, _, _) ← e.tile t
  let wi ← e.wire (key2 ty w)
  let pp ← wi.ppips.filterM fun (s, _) => do pure (!(← isRouteThrough e ty s w))
  let enabled := (en.find? (key2 t w)).getD []
  let always := (pp.filter (·.2 == 1)).map (·.1)
  let primary := enabled ++ always
  if !primary.isEmpty then return primary.map fun s => (t, w, s)
  return ((pp.filter (·.2 == 2)).map (·.1)).map fun s => (t, w, s)

def nodeDrivers (e : Lookup) (en : NTrie (List Nat)) (node : List (Nat × Nat)) :
    Option (List Drive) :=
  node.flatMapM fun (t, w) => do
    let (ty, _, _) ← e.tile t
    let wi ← e.wire (key2 ty w)
    let sites := (wi.pins.filter (·.2.2)).map fun (s, p, _) => Drive.site (t, s, p)
    let pips := (← wireDrivers e en t w).map Drive.pip
    pure (sites ++ pips)

/-- Follow drivers back from `(t, w)` to a site output pin. `none` inside
`some`: undriven. Outer `none`: an error (missing data, loop, a node with
more than one driver, or out of steps). -/
def trace (e : Lookup) (en : NTrie (List Nat)) (nodeFuel : Nat) :
    Nat → Nat → Nat → List (Nat × Nat) → List PipId → Option (Option (PinId × List PipId))
  | 0, _, _, _, _ => none
  | f + 1, t, w, visited, pips => do
    let node ← nodeOf e nodeFuel [(t, w)] []
    if node.any visited.contains then none
    match ← nodeDrivers e en node with
    | [] => some none
    | [.site p] => some (some (p, pips))
    | [.pip (pt, pw, ps)] => trace e en nodeFuel f pt ps (node ++ visited) ((pt, pw, ps) :: pips)
    | _ => none

/-! ### The design -/

/-- A routed input pin: the pin, its source pin, the PIPs passed. -/
structure Conn where
  input : PinId
  source : PinId
  pips : List PipId
  deriving Repr, Inhabited, Lean.ToExpr

structure Result where
  conns : List Conn
  undriven : List PinId
  unwired : List PinId
  deriving Repr, Inhabited, Lean.ToExpr

/-- What tracing gave for one input pin: `none` unwired, `some none`
undriven, `some (some (source, pips))` driven. -/
abbrev Traced := PinId × Option (Option (PinId × List PipId))

/-- The enabled PIPs by destination: `key2 tile wire` -> source wires. -/
def enTrie (enabled : List PipId) : NTrie (List Nat) :=
  NTrie.group (enabled.map fun (t, d, s) => (key2 t d, s))

/-- Trace every input pin of every site of tile `t`. -/
def tileTraces (e : Lookup) (en : NTrie (List Nat)) (t : Nat) : Option (List Traced) := do
  let traceFuel := 64
  let nodeFuel := 512
  let (ty, _, _) ← e.tile t
  let sites ← e.sites ty
  (sites.zipIdx).flatMapM fun (s, si) =>
    s.inputs.mapM fun (p, w?) => do
      match w? with
      | none => pure ((t, si, p), (none : Option (Option (PinId × List PipId))))
      | some w => pure ((t, si, p), some (← trace e en nodeFuel traceFuel t w [] []))

/-- The result from the traces; every enabled PIP must be on a traced path. -/
def finish (enabled : List PipId) (results : List Traced) : Option Result := do
  let conns := results.filterMap fun (pin, r) =>
    match r with
    | some (some (src, pips)) => some { input := pin, source := src, pips }
    | _ => none
  let undriven := results.filterMap fun (pin, r) => if r == some none then some pin else none
  let unwired := results.filterMap fun (pin, r) => if r.isNone then some pin else none
  -- every enabled PIP is on a traced path: the PIPs on traced paths as a
  -- set, keyed by `key2 (key2 tile dst) src` (all ids below 2^20)
  let used : NTrie Unit :=
    NTrie.ofList ((conns.flatMap (·.pips)).map fun (t, d, s) => (key2 (key2 t d) s, ()))
  guard (enabled.all fun (t, d, s) => (used.find? (key2 (key2 t d) s)).isSome)
  return { conns, undriven, unwired }

/-- Wire the design: trace every input pin of every site in `tiles`; every
enabled PIP must be on a traced path. `enabled` are the design's PIP
features. One trace per tile, so that the kernel can check the tiles as
separate theorems (`routeIds_eq`). -/
def route (e : Lookup) (tiles : List Nat) (enabled : List PipId) : Option Result := do
  let results ← tiles.mapM (tileTraces e (enTrie enabled))
  finish enabled results.flatten

/-! ### From decoded features to named routing -/

/-- The PIP features among the decoded features `(tile, tile type, first,
rest)`: those whose `first.rest` is a PIP or pseudo-PIP of the tile type
(the type's table is complete, so absence means "not a PIP"). -/
def enabledPips (e : Lookup) (feats : List (Nat × Nat × Nat × Nat)) : Option (List PipId) :=
  feats.filterMapM fun (t, ty, f, r) => do
    let tab ← e.pips ty
    pure (if ((tab.find? f).getD []).contains r then some (t, f, r) else none)

/-- The decoded plain features by ids, `(tile, tile type, first, rest)`. -/
def featIds (sfs : List BitCheck.SiteFeat) : List (Nat × Nat × Nat × Nat) :=
  (sfs.filter (·.word.isEmpty)).map fun f => (f.tileId, f.typeId, f.firstId, f.restId)

/-- The routing by ids, from the decoder's features. -/
def routeIds (e : Lookup) (tiles : List Nat) (sfs : List BitCheck.SiteFeat) : Option Result := do
  route e tiles (← enabledPips e (featIds sfs))

/-- `routeIds` from its parts. -/
theorem routeIds_eq (e : Lookup) (tiles : List Nat) (sfs : List BitCheck.SiteFeat)
    (enabled : List PipId) (en : NTrie (List Nat)) (rss : List (List Traced)) (res : Result)
    (h1 : enabledPips e (featIds sfs) = some enabled) (h2 : enTrie enabled = en)
    (hm : tiles.mapM (tileTraces e en) = some rss) (h4 : finish enabled rss.flatten = some res) :
    routeIds e tiles sfs = some res := by
  simp [routeIds, route, h1, h2, hm, h4]

def pinName (e : Lookup) (p : PinId) : Option Route.SitePin := do
  let (t, si, pin) := p
  let (ty, _, _) ← e.tile t
  let s ← (← e.sites ty)[si]?
  pure { tile := ← e.name t, site := ← e.name s.name, siteType := ← e.name s.siteType,
         x := s.x, y := s.y, pin := ← e.name pin }

/-- The routing of a design, with names, as `Route.route` gives it.
`tiles` are the tiles with features; `feats` the decoded features by ids. -/
def routing (e : Lookup) (tiles : List Nat) (feats : List (Nat × Nat × Nat × Nat)) :
    Option Route.Routing := do
  let en ← enabledPips e feats
  let r ← route e tiles en
  let conns ← r.conns.mapM fun c => do
    pure ({ input := ← pinName e c.input, source := ← pinName e c.source,
            pips := ← c.pips.mapM fun (t, d, s) => do
              pure ({ tile := ← e.name t, dst := ← e.name d, src := ← e.name s } : Route.Pip) }
          : Route.Conn)
  return { conns, undriven := ← r.undriven.mapM (pinName e), unwired := ← r.unwired.mapM (pinName e) }

end VeryFPGA.RouteCheck
