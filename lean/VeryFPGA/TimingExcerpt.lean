/-
Build-time production of the timing certificate, in the scheme of
`RouteExcerpt.lean`: `TimingCheck.slacks` runs here as compiled code with
timing lookups that read the X-Ray database and record each answer; the
certificate is the recorded answers plus every entry of the slice SDF
files.

Trusted: that each recorded answer and each SDF entry is what the database
says, read here with exact decimal conversion (`parseDec`). Not trusted:
that the recording is complete; the kernel re-runs the analysis on it, and
a missing entry makes that fail.
-/
import Lean
import Std.Data.HashMap
import VeryFPGA.RouteExcerpt
import VeryFPGA.TimingCheck

open Lean

namespace VeryFPGA.TimingExcerpt

open RouteCheck TimingCheck

/-- Decimal string to an integer scaled by `10 ^ scale`, exactly; an
error if it has more than `scale` decimals or is not a decimal. -/
def parseDec (s : String) (scale : Nat) : Except String Int := do
  let (neg, body) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
  let (ip, fp) ← match body.splitOn "." with
    | [i] => pure (i, "")
    | [i, f] => pure (i, f)
    | _ => throw s!"not a decimal: {s}"
  unless !ip.isEmpty && ip.all Char.isDigit && fp.all Char.isDigit do throw s!"not a decimal: {s}"
  unless fp.length ≤ scale do throw s!"more than {scale} decimals: {s}"
  let v := (ip ++ fp).toNat! * 10 ^ (scale - fp.length)
  pure (if neg then -(v : Int) else v)

def resScale : Nat := 16
def capScale : Nat := 3
/-- Database delays are in ns; `tu` is 1e-34 s. -/
def delayScale : Nat := 25

def natOf (s : String) (scale : Nat) : IO Nat := do
  let v ← IO.ofExcept (parseDec s scale)
  if v < 0 then throw (IO.userError s!"negative value {s}")
  pure v.toNat

def strOf (j : Json) : IO String := IO.ofExcept j.getStr?

/-- `"res"`/`"cap"`/`"in_cap"` value: absent or null is 0 (prjxray `tile.py`). -/
def optNat (j : Json) (k : String) (scale : Nat) : IO Nat :=
  match j.getObjVal? k with
  | .ok .null => pure 0
  | .ok v => do natOf (← strOf v) scale
  | .error _ => pure 0

def delays4 (j : Json) : IO (Nat × Nat × Nat × Nat) := do
  let a ← IO.ofExcept (j.getArr?)
  match ← a.toList.mapM fun v => do natOf (← strOf v) delayScale with
  | [a, b, c, d] => pure (a, b, c, d)
  | _ => throw (IO.userError "delay: expected four values")

/-- Timing tables of one tile type. -/
structure TypeT where
  pips : Std.HashMap (String × String) PipT
  wires : Std.HashMap String (Nat × Nat)
  /-- per site, in JSON order: pin -> timing -/
  sites : Array (Std.HashMap String PinT)

def pipT (j : Json) : IO PipT := do
  let delays ← match j.getObjVal? "delay" with
    | .ok .null => pure none
    | .ok v => pure (some (← delays4 v))
    | .error _ => pure none
  pure { delays, res := ← optNat j "res" resScale, cap := ← optNat j "in_cap" capScale }

def loadType (root ty : String) : IO TypeT := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{root}/tile_type_{ty}.json"))
  let mut pips : Std.HashMap (String × String) PipT := {}
  for (_, p) in ← Route.jsonObj (← IO.ofExcept (j.getObjVal? "pips")) "pips" do
    let src ← Route.getStr p "src_wire"
    let dst ← Route.getStr p "dst_wire"
    pips := pips.insert (dst, src) (← pipT (← IO.ofExcept (p.getObjVal? "src_to_dst")))
    if (← Route.getStr p "is_directional") != "1" then
      pips := pips.insert (src, dst) (← pipT (← IO.ofExcept (p.getObjVal? "dst_to_src")))
  let mut wires : Std.HashMap String (Nat × Nat) := {}
  for (w, rc) in ← Route.jsonObj (← IO.ofExcept (j.getObjVal? "wires")) "wires" do
    if rc.isNull then wires := wires.insert w (0, 0)
    else wires := wires.insert w (← natOf (← Route.getStr rc "res") resScale,
                                  ← natOf (← Route.getStr rc "cap") capScale)
  let sitesJ ← IO.ofExcept (j.getObjValAs? (Array Json) "sites")
  let sites ← sitesJ.mapM fun s => do
    let mut m : Std.HashMap String PinT := {}
    for (pin, pj) in ← Route.jsonObj (← IO.ofExcept (s.getObjVal? "site_pins")) "site_pins" do
      -- a pin without timing data has no entry; asking for it fails the check
      if pj.isNull then continue
      match pj.getObjVal? "delay" with
      | .ok d =>
        m := m.insert pin { delays := ← delays4 d, res := ← optNat pj "res" resScale,
                            cap := ← optNat pj "cap" capScale }
      | .error _ => continue
    pure m
  pure { pips, wires, sites }

/-! ### SDF -/

/-- The numbers in `(a::b)(c::d)`, scaled to `tu`. -/
def sdfVals (s : String) : IO (List Int) := do
  let parts := (s.splitOn "(").flatMap (·.splitOn ")") |>.flatMap (·.splitOn "::")
    |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  parts.mapM fun p => IO.ofExcept (parseDec p delayScale)

/-- All `IOPATH` and `SETUP`/`HOLD` entries of an SDF file. Any other
entry inside a cell is ignored only if it is a kind not used here
(`RECOVERY`, `REMOVAL`); anything unrecognised is an error. -/
def parseSdf (path : String) : IO (List CellIo × List CellCk) := do
  let mut cell := ""
  let mut inst := ""
  let mut ios : Array CellIo := #[]
  let mut cks : Array CellCk := #[]
  for line in (← IO.FS.readFile path).splitOn "\n" do
    let l := line.trimAscii.toString
    let ws := (l.splitOn " ").filter (!·.isEmpty)
    match ws with
    | "(CELLTYPE" :: n :: _ => cell := ((n.dropEnd 1).toString).replace "\"" ""
    | "(INSTANCE" :: n :: _ => inst := (n.dropEnd 1).toString
    | "(INSTANCE)" :: _ => inst := ""
    | "(IOPATH" :: a :: b :: rest =>
      ios := ios.push { cell, inst, src := a, dst := b, vals := ← sdfVals (" ".intercalate rest) }
    | k :: pin :: "(posedge" :: "CLK)" :: rest =>
      if k == "(SETUP" || k == "(HOLD" then
        cks := cks.push { cell, kind := (k.drop 1).toString, pin, vals := ← sdfVals (" ".intercalate rest) }
      else if k == "(RECOVERY" || k == "(REMOVAL" then pure ()
      else throw (IO.userError s!"{path}: unknown SDF entry: {l}")
    | [] | ["(DELAYFILE"] | ["(CELL"] | ["(DELAY"] | ["(ABSOLUTE"] | ["(TIMINGCHECK"] | [")"] => pure ()
    | "(SDFVERSION" :: _ | "(TIMESCALE" :: _ =>
      if ws == ["(TIMESCALE", "1ns)"] || ws.head? == some "(SDFVERSION" then pure ()
      else throw (IO.userError s!"{path}: unexpected {l}")
    | _ => throw (IO.userError s!"{path}: unknown SDF line: {l}")
  pure (ios.toList, cks.toList)

/-- The slice SDF files. -/
def sliceSdfs : List String := ["CLBLL_L", "CLBLL_R", "CLBLM_L", "CLBLM_R"]

/-! ### Recording -/

structure Records where
  types : IO.Ref (Std.HashMap String TypeT)
  pips : IO.Ref (Std.HashMap Nat PipT)
  wires : IO.Ref (Std.HashMap Nat (Nat × Nat))
  pins : IO.Ref (Std.HashMap Nat PinT)

def typeT (root : String) (r : Records) (ty : String) : IO TypeT := do
  if let some t := (← r.types.get).get? ty then return t
  let t ← loadType root ty
  r.types.modify (·.insert ty t)
  pure t

def nameOf (e : Lookup) (i : Nat) : IO String :=
  match e.name i with
  | some s => pure s
  | none => throw (IO.userError s!"no name with id {i}")

def pipIO (root : String) (e : Lookup) (r : Records) (k : Nat) : IO PipT := do
  let s ← nameOf e (k % 2 ^ 20)
  let d ← nameOf e (k / 2 ^ 20 % 2 ^ 20)
  let ty ← nameOf e (k / 2 ^ 20 / 2 ^ 20)
  let some v := (← typeT root r ty).pips.get? (d, s)
    | throw (IO.userError s!"no PIP timing {ty} {s} -> {d}")
  r.pips.modify (·.insert k v)
  pure v

def wireIO (root : String) (e : Lookup) (r : Records) (k : Nat) : IO (Nat × Nat) := do
  let w ← nameOf e (k % 2 ^ 20)
  let ty ← nameOf e (k / 2 ^ 20)
  let some v := (← typeT root r ty).wires.get? w
    | throw (IO.userError s!"no wire timing {ty} {w}")
  r.wires.modify (·.insert k v)
  pure v

def pinIO (root : String) (e : Lookup) (r : Records) (k : Nat) : IO PinT := do
  let pin ← nameOf e (k % 2 ^ 20)
  let si := k / 2 ^ 20 % 2 ^ 20
  let ty ← nameOf e (k / 2 ^ 20 / 2 ^ 20)
  let some v := (← typeT root r ty).sites[si]?.bind (·.get? pin)
    | throw (IO.userError s!"no site pin timing {ty} site {si} {pin}")
  r.pins.modify (·.insert k v)
  pure v

unsafe def recording (root : String) (e : Lookup) (r : Records) (cells : List CellIo)
    (checks : List CellCk) : TLookup :=
  let run {α : Type} (act : IO α) : Option α :=
    match unsafeBaseIO act.toBaseIO with
    | .ok a => some a
    | .error _ => none
  { pip := fun k => run (pipIO root e r k)
    wire := fun k => run (wireIO root e r k)
    pin := fun k => run (pinIO root e r k)
    cells, checks }

/-- Build the timing certificate for a design already decoded, routed and
grouped (`e`, `rt`, `ph` from the bitstream certificate). -/
unsafe def build (root : String) (e : Lookup) (rt : Result) (ph : Phys.PhysDesign)
    (period : Nat) : IO TimingEx := do
  let mut cells : List CellIo := []
  let mut checks : List CellCk := []
  for f in sliceSdfs do
    let (io, ck) ← parseSdf s!"{root}/timings/{f}.sdf"
    for c in io do
      unless cells.contains c do cells := cells ++ [c]
    for c in ck do
      unless checks.contains c do checks := checks ++ [c]
  let r : Records := { types := ← IO.mkRef {}, pips := ← IO.mkRef {}, wires := ← IO.mkRef {},
                       pins := ← IO.mkRef {} }
  -- the result is not needed: this run only fills the records; the slacks
  -- are computed again from the finished certificate
  let some _ := slacks e (recording root e r cells checks) rt ph period
    | throw (IO.userError "timing analysis failed on the database")
  pure { pips := NTrie.ofList (← r.pips.get).toList
         wires := NTrie.ofList (← r.wires.get).toList
         pins := NTrie.ofList (← r.pins.get).toList
         cells, checks }

end VeryFPGA.TimingExcerpt

namespace VeryFPGA

/-- A slack in `tu` as ns with three decimals (rounded toward zero), for
messages. -/
def showNs (t : Int) : String :=
  let ps := t.natAbs / TimingCheck.ps
  let frac := toString (ps % 1000)
  s!"{if t < 0 then "-" else ""}{ps / 1000}.{"".pushn '0' (3 - frac.length)}{frac}"

open Lean Elab Command in
/-- `load_timing_cert foo for cert from "design.bit" xray "<family>" "<die>"
"<part>" period_ps <n>` builds the timing certificate of a bitstream whose
certificate `cert` was made by `load_bit_cert` from the same file, and
defines, without compiled code:

- `foo : TimingCheck.TimingEx`: the recorded timing data and the slice SDF;
- `foo.slacks : Int × Int × Int`: worst setup, hold and slow-corner hold
  slack in `tu` (1e-34 s, see `TimingCheck.slacks`);
- `foo.slacks_eq : TimingCheck.slacks cert.excerpt.lookup foo.lookup
  cert.route cert.phys (n * TimingCheck.ps) = some foo.slacks`, proved by
  `Eq.refl`: the kernel runs the analysis.

`cert`'s route and design are recomputed here from the same file (the
build is deterministic); were they different, the kernel check would fail. -/
elab "load_timing_cert " id:ident " for " cert:ident " from " path:str " xray " fam:str dev:str
    part:str " period_ps " per:num : command => do
  let some dbRoot ← IO.getEnv "PRJXRAY_DB_DIR"
    | throwError "load_timing_cert: PRJXRAY_DB_DIR is not set (load .envrc: run `direnv allow` in the repository)"
  let root := s!"{dbRoot}/{fam.getString}"
  let certName ← liftCoreM <| realizeGlobalConstNoOverload cert
  let c ← try unsafe RouteExcerpt.build root dev.getString part.getString path.getString
    catch ex => throwError "bitstream rejected: {ex.toMessageData}"
  let L := c.excerpt.lookup
  let some dec := BitCheck.decodeAll c.bits | throwError "bitstream rejected: decode failed"
  let some rt := RouteCheck.routeIds L dec.2.2 dec.2.1 | throwError "bitstream rejected: routing failed"
  let some ph := PhysCheck.build L rt dec.2.1 | throwError "bitstream rejected: site grouping failed"
  let period := per.getNat * TimingCheck.ps
  let t ← try unsafe TimingExcerpt.build root L rt ph period
    catch ex => throwError "timing rejected: {ex.toMessageData}"
  let some sl := TimingCheck.slacks L t.lookup rt ph period
    | throwError "timing rejected: the recorded data is incomplete"
  logInfo m!"worst setup slack {showNs sl.1} ns, worst hold slack {showNs sl.2.1} ns, \
    worst slow-corner hold slack {showNs sl.2.2} ns (period {per.getNat} ps, zero clock skew)"
  let name := (← getCurrNamespace) ++ id.getId
  let z := Level.zero
  let one := Level.succ Level.zero
  let slT := toTypeExpr (Int × Int × Int)
  let optT := mkApp (mkConst ``Option [z]) slT
  let certE := mkConst certName
  let periodE ← liftTermElabM <| Meta.mkAppM ``HMul.hMul #[toExpr per.getNat, mkConst ``TimingCheck.ps]
  let lhs := mkAppN (mkConst ``TimingCheck.slacks)
    #[mkApp (mkConst ``RouteCheck.Excerpt.lookup) (mkApp (mkConst ``RouteExcerpt.Cert.excerpt) certE),
      mkApp (mkConst ``TimingCheck.TimingEx.lookup) (mkConst name),
      mkConst (certName ++ `route), mkConst (certName ++ `phys), periodE]
  let defn (n : Name) (ty v : Expr) : Declaration := .defnDecl {
    name := n, levelParams := [], type := ty, value := v, hints := .regular 0, safety := .safe }
  let thmT := mkApp3 (mkConst ``Eq [one]) optT lhs
    (mkApp2 (mkConst ``Option.some [z]) slT (mkConst (name ++ `slacks)))
  let thm : Declaration := .thmDecl {
    name := name ++ `slacks_eq, levelParams := [], type := thmT
    value := mkApp2 (mkConst ``Eq.refl [one]) optT lhs }
  liftCoreM do
    addDecl <| defn name (mkConst ``TimingCheck.TimingEx) (toExpr t)
    addDecl <| defn (name ++ `slacks) slT (toExpr sl)
    for n in [name, name ++ `slacks] do
      enableRealizationsForConst n
    -- the kernel runs the timing analysis on the certificate
    addDecl thm

end VeryFPGA
