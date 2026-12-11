/-
Grouping a decoded and routed design into configured sites, as definitions
the Lean kernel evaluates: the kernel-checked counterpart of
`Phys.build` (see there for the naming rules).

Inputs: the decoder's features (`BitCheck.SiteFeat`, names already split
into components), the routing by ids (`RouteCheck.Result`), and the
excerpt's lookups, including each tile's global site names already split
into prefix and coordinates, and package pins.

Steps, all evaluated by the kernel:
- the sites of the design are the sites of all routed, undriven and
  unwired pins;
- each tile-local site is paired with the global site of the same type and
  the same rank by coordinates (ranks instead of sorting);
- a site's FASM prefix follows prjxray's `segmaker.py`: `SLICEL_X<x%2>`,
  `IOB_Y<y%2>` (also `ILOGIC`, `OLOGIC`, `IDELAY`), `BUFGCTRL.<name>`,
  `BUFHCE.<name>`;
- each non-PIP feature goes to the one site of its tile whose prefix it
  starts with, or is a tile feature; two candidate sites fail;
- configured sites are those with features and those driving their
  inputs, ordered by global coordinates, then tile and site index;
- inputs are taken from the routing: a `TIEOFF` source is a constant,
  another configured site's output a pin, anything else `none`.

Written for the kernel: structural recursion, string append and equality,
`Nat` keys.
-/
import VeryFPGA.RouteCheck
import VeryFPGA.Phys

namespace VeryFPGA.PhysCheck

open RouteCheck

/-- `(x, y)` before `(x', y')`. -/
def lessXY (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- The global site paired with tile-local site `k = (tile, site index)`. -/
def globalOf (e : Lookup) (k : Nat × Nat) : Option SiteGlobal := do
  let (ty, _, _) ← e.tile k.1
  let sites ← e.sites ty
  let s ← sites[k.2]?
  let same := sites.filter (·.siteType == s.siteType)
  let rank := (same.filter fun s' => lessXY (s'.x, s'.y) (s.x, s.y)).length
  let gs := (← e.globals k.1).filter (·.siteType == s.siteType)
  guard (gs.length == same.length)
  gs.find? fun g => (gs.filter fun g' => lessXY (g'.gx, g'.gy) (g.gx, g.gy)).length == rank

def parity (n : Nat) : String := if n % 2 == 0 then "0" else "1"

/-- FASM prefix of a site as name components (prjxray `segmaker.py`). -/
def prefixOf (siteType : String) (g : SiteGlobal) : List String :=
  if siteType == "SLICEL" || siteType == "SLICEM" then [siteType ++ "_X" ++ parity g.gx]
  else if g.pre == "IOB" || g.pre == "ILOGIC" || g.pre == "OLOGIC" || g.pre == "IDELAY" then
    [g.pre ++ "_Y" ++ parity g.gy]
  else if siteType == "BUFGCTRL" || siteType == "BUFHCE" then [siteType, g.name]
  else []

/-- `p` is a proper prefix of `xs`. -/
def properPrefix : List String → List String → Bool
  | [], _ :: _ => true
  | a :: p, b :: xs => a == b && properPrefix p xs
  | _, _ => false

/-- A site of the design with what the grouping needs. -/
structure SiteData where
  key : Nat × Nat
  tile : String
  siteType : String
  global : SiteGlobal
  pre : List String

def siteData (e : Lookup) (k : Nat × Nat) : Option SiteData := do
  let (ty, _, _) ← e.tile k.1
  let s ← (← e.sites ty)[k.2]?
  let g ← globalOf e k
  let st ← e.name s.siteType
  pure { key := k, tile := ← e.name k.1, siteType := st, global := g, pre := prefixOf st g }

def isPip (e : Lookup) (f : BitCheck.SiteFeat) : Option Bool := do
  let tab ← e.pips f.typeId
  pure (f.word.isEmpty && ((tab.find? f.firstId).getD []).contains f.restId)

/-- Word bits, entry 0 first, from a `SiteFeat` word (highest index first). -/
def wordBits (word : List (Nat × Bool)) : List Bool :=
  let hi := word.foldl (fun m (i, _) => max m i) 0
  (List.range (hi + 1)).map fun i => (word.lookup i).getD false

/-- Insertion of a site into a list ordered by global coordinates, then
tile id and site index. -/
def insertSite (d : SiteData) : List SiteData → List SiteData
  | [] => [d]
  | x :: xs =>
    let before := lessXY (d.global.gx, d.global.gy) (x.global.gx, x.global.gy) ||
      ((d.global.gx, d.global.gy) == (x.global.gx, x.global.gy) && lessXY d.key x.key)
    if before then d :: x :: xs else x :: insertSite d xs

def build (e : Lookup) (r : Result) (sfs : List BitCheck.SiteFeat) : Option Phys.PhysDesign := do
  let pins := r.conns.map (·.input) ++ r.conns.map (·.source) ++ r.undriven ++ r.unwired
  let keys := (pins.map fun (t, s, _) => (t, s)).eraseDups
  let sites ← keys.mapM (siteData e)
  -- features: PIPs out; others to the one site whose prefix they extend
  let nonPip ← sfs.filterM fun f => do pure (!(← isPip e f))
  let assigned ← nonPip.mapM fun f => do
    let parts := f.first :: f.rest
    let owners := sites.filter fun d => d.key.1 == f.tileId && !d.pre.isEmpty &&
      properPrefix d.pre parts
    match owners with
    | [d] => pure (some d.key, f, BitCheck.joinDot (parts.drop d.pre.length))
    | [] => pure (none, f, f.name)
    | _ => none
  let featured := sites.filter fun d => assigned.any (·.1 == some d.key)
  let drivers := r.conns.filterMap fun c =>
    if featured.any (·.key == (c.input.1, c.input.2.1)) then some (c.source.1, c.source.2.1)
    else none
  let driverSites ← drivers.filterMapM fun k => do
    let d ← siteData e k
    pure (if d.siteType == "TIEOFF" then none else some d)
  let all := (featured ++ driverSites).foldl (fun acc d =>
    if acc.any (·.key == d.key) then acc else acc ++ [d]) []
  let configured := all.foldl (fun acc d => insertSite d acc) []
  let srcOf (p : PinId) : Option Phys.Src := do
    let d ← siteData e (p.1, p.2.1)
    let pin ← e.name p.2.2
    if d.siteType == "TIEOFF" then
      pure (if pin == "HARD1" then .const true else if pin == "HARD0" then .const false
            else .none "TIEOFF pin")
    else
      match configured.findIdx? (·.key == d.key) with
      | some i => pure (.pin i pin)
      | none => pure (.none "driven by a site outside the design")
  let psites ← configured.mapM fun d => do
    let mine := assigned.filter (·.1 == some d.key)
    let driven ← (r.conns.filter fun c => (c.input.1, c.input.2.1) == d.key).mapM fun c => do
      pure (← e.name c.input.2.2, ← srcOf c.source)
    let undriven ← (r.undriven.filter fun (t, s, _) => (t, s) == d.key).mapM fun (_, _, p) => do
      pure (← e.name p, Phys.Src.none "undriven")
    let unwired ← (r.unwired.filter fun (t, s, _) => (t, s) == d.key).mapM fun (_, _, p) => do
      pure (← e.name p, Phys.Src.none "unwired")
    pure ({ tile := d.tile, siteType := d.siteType, name := d.global.name,
            fasm := BitCheck.joinDot d.pre, packagePin := d.global.packagePin,
            features := (mine.filter (·.2.1.word.isEmpty)).map (·.2.2),
            words := (mine.filter (!·.2.1.word.isEmpty)).map fun (_, f, n) => (n, wordBits f.word),
            inputs := driven ++ undriven ++ unwired } : Phys.PSite)
  let tileFeatures := (assigned.filter (·.1.isNone)).map fun (_, f, n) => (f.tile, n)
  return { sites := psites, tileFeatures }

end VeryFPGA.PhysCheck
