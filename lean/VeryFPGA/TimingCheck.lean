/-
Static timing of the flip-flop-to-flip-flop data paths of a routed design,
as definitions the Lean kernel evaluates.

What is computed: for every used flip-flop, the latest and earliest arrival
of a new value at its `D` input after a clock edge, and from those the
worst setup slack and the worst hold slack, all with **zero clock skew**
(prjxray does not model clock nets; see TRUST.md).

Units: integers, exact. Times in `tu` = 1e-34 s; resistance stored as
1e16 x the database value, capacitance as 1e3 x the database value. The
database values multiply to ns x 1e6 (prjxray `tile.py`: each is divided by
1e3 and their product is in ns), so the stored integers multiply to `tu`.
The scales are the most decimals any database value has (16 for
resistance, 3 for capacitance and delays).

Delay model (the assumptions are listed in TRUST.md, section 6):
- interconnect, per routed connection: the intrinsic delays of the source
  pin, every PIP and the sink pin, plus (setup only) an RC bound: (source
  drive resistance + every PIP's resistance + every wire's resistance on
  the path) x (capacitance of the whole net: every wire of every connection
  from the same source, every PIP input and every sink pin). Every term of
  prjxray's Elmore sum is one resistance on the path times a capacitance
  downstream of it, which is at most the whole net, so this bounds it;
- cells: SDF `IOPATH` entries. Setup takes the largest value over all
  variants of the cell, both value groups and (for LUTs) all four LUTs of
  the slice; hold the smallest;
- carry: an input with no SDF entry to an output has no path to it; every
  logical dependency of the CARRY4 must have an entry, else the check fails;
- flip-flop (all eight per slice): clock-to-out, setup and hold of
  `DIN` and `CE` likewise; for the synchronous `SR`, which has no SDF
  check, the data sheet values `srSetupDS189`/`srHoldDS189` (an
  assumption, see TRUST.md);
- the slice multiplexers have no SDF entry: the hop from the carry sum,
  `O6`, `O5` or the bypass pin to a flip-flop `D`, and the output selector
  to the `?MUX` pins: 0 for hold, `mux` for setup (an assumption, see
  TRUST.md);
- inputs from input pads are asynchronous and not timed (each is read
  by one synchronizer flip-flop; that it settles is assumed).
-/
import VeryFPGA.PhysCheck
import VeryFPGA.PhysImpl

namespace VeryFPGA.TimingCheck

open RouteCheck Phys

/-- Timing of a PIP in the direction it is used, from `tile_type_*.json`:
intrinsic delays (fast min, fast max, slow min, slow max), `none` for a
pass transistor; drive resistance; input capacitance (0 where the database
has none). -/
structure PipT where
  delays : Option (Nat × Nat × Nat × Nat)
  res : Nat
  cap : Nat
  deriving Repr, Inhabited, Lean.ToExpr

/-- Timing of a site pin: intrinsic delays, drive resistance (outputs),
capacitance (inputs); the missing one is 0. -/
structure PinT where
  delays : Nat × Nat × Nat × Nat
  res : Nat
  cap : Nat
  deriving Repr, Inhabited, Lean.ToExpr

/-- An SDF `IOPATH`: cell type, instance, input, output, the values of its
two groups (min and max of each). -/
structure CellIo where
  cell : String
  inst : String
  src : String
  dst : String
  vals : List Int
  deriving Repr, Inhabited, BEq, Lean.ToExpr

/-- An SDF timing check: cell type, `SETUP`/`HOLD`, data pin, values. -/
structure CellCk where
  cell : String
  kind : String
  pin : String
  vals : List Int
  deriving Repr, Inhabited, BEq, Lean.ToExpr

/-- The timing data of a certificate. -/
structure TimingEx where
  /-- `key2 (key2 tileType dst) src` -> PIP timing. -/
  pips : NTrie PipT
  /-- `key2 tileType wire` -> (resistance, capacitance). -/
  wires : NTrie (Nat × Nat)
  /-- `key2 (key2 tileType siteIndex) pin` -> site pin timing. -/
  pins : NTrie PinT
  /-- Every entry of the slice SDF files (`CLBLL_L`, `CLBLL_R`, `CLBLM_L`,
  `CLBLM_R`). -/
  cells : List CellIo
  checks : List CellCk
  deriving Repr, Inhabited, Lean.ToExpr

/-- The timing lookups, with the same build-time recording scheme as
`RouteCheck.Lookup`. -/
structure TLookup where
  pip : Nat → Option PipT
  wire : Nat → Option (Nat × Nat)
  pin : Nat → Option PinT
  cells : List CellIo
  checks : List CellCk

def TimingEx.lookup (t : TimingEx) : TLookup :=
  { pip := t.pips.find?, wire := t.wires.find?, pin := t.pins.find?, cells := t.cells,
    checks := t.checks }

/-- 1 ps in `tu`. -/
def ps : Nat := 10 ^ 22

def maxOf (l : List Int) : Int := l.foldl max (l.headD 0)
def minOf (l : List Int) : Int := l.foldl min (l.headD 0)

def dmax (d : Nat × Nat × Nat × Nat) : Int := max (max d.1 d.2.1) (max d.2.2.1 d.2.2.2)
def dmin (d : Nat × Nat × Nat × Nat) : Int := min (min d.1 d.2.1) (min d.2.2.1 d.2.2.2)
/-- the slow-corner minimum (third value) -/
def dslow (d : Nat × Nat × Nat × Nat) : Int := d.2.2.1

/-- A delay or an arrival time: latest over both corners (`hi`), earliest
over both corners (`lo`), earliest in the slow corner (`loSlow`). The SDF
timing checks are slow-corner values only (prjxray `utils/makesdf.py`
drops the fast-corner ones), so hold is checked twice: `lo` against them
(mixing corners) and `loSlow` against them (one corner). -/
structure Dl where
  hi : Int
  lo : Int
  loSlow : Int
  deriving Repr, Inhabited

def Dl.add (a b : Dl) : Dl := ⟨a.hi + b.hi, a.lo + b.lo, a.loSlow + b.loSlow⟩

def sum (l : List Nat) : Nat := l.foldl (· + ·) 0
def isum (l : List Int) : Int := l.foldl (· + ·) 0

/-! ### Interconnect -/

/-- Sum of resistances and of capacitances of the wires of a node. -/
def nodeRC (e : Lookup) (te : TLookup) (node : List (Nat × Nat)) : Option (Nat × Nat) :=
  node.foldlM (fun (r, c) (t, w) => do
    let (ty, _, _) ← e.tile t
    let (wr, wc) ← te.wire (key2 ty w)
    pure (r + wr, c + wc)) (0, 0)

/-- The input pin's wire. -/
def inputWire (e : Lookup) (p : PinId) : Option Nat := do
  let (ty, _, _) ← e.tile p.1
  let s ← (← e.sites ty)[p.2.1]?
  let (_, w?) ← s.inputs.find? (·.1 == p.2.2)
  w?

/-- The nodes of a connection: the node of each PIP's source wire and of
each PIP's destination wire, and the input pin's node. -/
def connNodes (e : Lookup) (c : Conn) : Option (List (List (Nat × Nat))) := do
  let ends ← c.pips.mapM fun (t, d, s) => do
    pure [← nodeOf e 512 [(t, s)] [], ← nodeOf e 512 [(t, d)] []]
  let last ← nodeOf e 512 [(c.input.1, ← inputWire e c.input)] []
  pure ((ends.flatten ++ [last]).eraseDups)

def pinT (e : Lookup) (te : TLookup) (p : PinId) : Option PinT := do
  let (ty, _, _) ← e.tile p.1
  te.pin (key2 (key2 ty p.2.1) p.2.2)

/-- What one routed connection contributes. -/
structure ConnT where
  conn : Conn
  /-- its nodes with their capacitance -/
  nodes : List (List (Nat × Nat) × Nat)
  /-- resistance on the path: source pin, PIPs, wires -/
  res : Nat
  /-- PIP input capacitances and the sink pin capacitance -/
  cap : Nat
  /-- sums of intrinsic delays -/
  intr : Dl

def connT (e : Lookup) (te : TLookup) (c : Conn) : Option ConnT := do
  let src ← pinT e te c.source
  let snk ← pinT e te c.input
  let ps ← c.pips.mapM fun (t, d, s) => do
    let (ty, _, _) ← e.tile t
    te.pip (key2 (key2 ty d) s)
  let nodes ← connNodes e c
  let rcs ← nodes.mapM (nodeRC e te)
  let ds := ps.filterMap (·.delays)
  pure { conn := c, nodes := nodes.zip (rcs.map (·.2))
         res := src.res + sum (ps.map (·.res)) + sum (rcs.map (·.1))
         cap := snk.cap + sum (ps.map (·.cap))
         intr := ⟨dmax src.delays + dmax snk.delays + isum (ds.map dmax),
                  dmin src.delays + dmin snk.delays + isum (ds.map dmin),
                  dslow src.delays + dslow snk.delays + isum (ds.map dslow)⟩ }

/-- Delay of connection `c` among the connections `all`: intrinsic delays,
plus for the latest the RC bound over its whole net. -/
def connDelay (all : List ConnT) (c : ConnT) : Dl :=
  let net := all.filter (·.conn.source == c.conn.source)
  let nodes := (net.flatMap (·.nodes)).foldl
    (fun acc n => if acc.any (·.1 == n.1) then acc else acc ++ [n]) []
  let cap := sum (nodes.map (·.2)) + sum (net.map (·.cap))
  { c.intr with hi := c.intr.hi + (c.res * cap : Nat) }

/-! ### Cells -/

/-- Largest and smallest value over all SDF delay entries of the given cell
types and instances from input `src` to output `dst`, and the smallest
slow-corner value; `none` if there is no such entry or one does not have
the four values (fast min, fast max, slow min, slow max: `makesdf.py`).
Names are compared exactly. -/
def ioRange (te : TLookup) (cells insts : List String) (src dst : String) : Option Dl :=
  let es := te.cells.filter fun c =>
    cells.contains c.cell && insts.contains c.inst && c.src == src && c.dst == dst
  let vs := es.flatMap (·.vals)
  if es.isEmpty || !es.all (·.vals.length == 4) then none
  else some ⟨maxOf vs, minOf vs, minOf (es.flatMap (·.vals.drop 2))⟩

/-- (largest, smallest) value of a timing check over the given cell types. -/
def ckRange (te : TLookup) (cells : List String) (kind pin : String) : Option (Int × Int) :=
  let vs := (te.checks.filter fun c =>
    cells.contains c.cell && c.kind == kind && c.pin == pin).flatMap (·.vals)
  if vs.isEmpty then none else some (maxOf vs, minOf vs)

/-- The CARRY4 cell types of the slice SDF: the same CARRY4 in different
surroundings (which inputs and neighbouring flip-flops are used); all of
them together cover whichever one applies. -/
def carryCells : List String :=
  ["CARRY4", "CARRY4_AX", "CARRY4_AX_LBOTH", "CARRY4_AX_LFF", "CARRY4_BX", "CARRY4_BX_LBOTH",
   "CARRY4_BX_LFF", "CARRY4_CX", "CARRY4_CX_LBOTH", "CARRY4_CX_LFF", "CARRY4_DX", "CARRY4_LBOTH",
   "CARRY4_LFF", "CARRY4_O5"]

/-- Flip-flop cell types of the slice SDF (the `_QH`/`_QL` variants carry
only asynchronous set/reset paths, which are not used). -/
def ffCells : List String := ["REG_INIT_FF", "FF_INIT"]

/-- Setup and hold requirement of the synchronous `SR` input, which the SDF
does not give: AMD DS189 (Spartan-7 data sheet) v1.11, Table 27 "CLB
Switching Characteristics", `TSRCK`/`TCKSR` "SR input to CLK on A - D
flip-flops", -1 speed grade (also -1L): 0.53 ns / 0.05 ns. Entered by hand
(a design decision); listed in TRUST.md. -/
def srSetupDS189 : Int := 530 * ps
def srHoldDS189 : Int := 50 * ps

def letters : List String := ["A", "B", "C", "D"]

def carryIns : List String := ["CIN", "CYINIT", "DI0", "DI1", "DI2", "DI3", "S0", "S1", "S2", "S3"]
def carryOuts : List String := ["O0", "O1", "O2", "O3", "CO0", "CO1", "CO2", "CO3"]

/-- `(input, output)` index pairs on which a CARRY4 output depends (UG953:
`O_j = S_j xor c_j`, `CO_j = S_j ? c_j : DI_j`, `c_(j+1) = CO_j`,
`c_0 = CIN` or `CYINIT`). -/
def carryDeps : List (Nat × Nat) :=
  ([0, 1].flatMap fun i => (List.range 8).map (i, ·)) ++
  (List.range 4).flatMap fun k =>
    ((List.range 4).filter (k ≤ ·)).flatMap (fun j => [(6 + k, j), (6 + k, 4 + j), (2 + k, 4 + j)]) ++
    ((List.range 4).filter (k < ·)).map (fun j => (2 + k, j))

/-- Cell delays, computed once. -/
structure CellD where
  clkQ : Dl
  /-- setup requirement (largest) -/
  setup : Int
  /-- hold requirement (largest) -/
  hold : Int
  /-- the same for the clock enable `CE` -/
  ceSetup : Int
  ceHold : Int
  /-- the same for the synchronous reset `SR` (`srSetupDS189`) -/
  srSetup : Int
  srHold : Int
  /-- the allowance for a slice multiplexer without SDF entry -/
  mux : Int
  /-- per LUT input `A1`..`A6`, to `O6` -/
  lut6 : List Dl
  /-- per LUT input `A1`..`A5`, to `O5` -/
  lut5 : List Dl
  /-- `input index * 8 + output index` -> delay -/
  carry : List (Nat × Dl)

def cellD (te : TLookup) : Option CellD := do
  let slice := ["SLICEL"]
  let clkQ ← ioRange te ffCells slice "CLK" "Q"
  let setup ← ckRange te ffCells "SETUP" "DIN"
  let hold ← ckRange te ffCells "HOLD" "DIN"
  let ceSetup ← ckRange te ffCells "SETUP" "CE"
  let ceHold ← ckRange te ffCells "HOLD" "CE"
  let muxes ← ["0", "1", "S0"].mapM fun p =>
    ioRange te ["SELMUX2_1"] ["SLICEL/F7AMUX", "SLICEL/F7BMUX", "SLICEL/F8MUX"] p "OUT"
  let lut6 ← (List.range 6).mapM fun k =>
    ioRange te ["LUT6"] (letters.map (s!"SLICEL/{·}6LUT")) s!"A{k + 1}" "O6"
  let lut5 ← (List.range 5).mapM fun k =>
    ioRange te ["LUT5"] (letters.map (s!"SLICEL/{·}5LUT")) s!"A{k + 1}" "O5"
  let carry := carryIns.zipIdx.flatMap fun (inp, i) => carryOuts.zipIdx.filterMap fun (out, j) =>
    (ioRange te carryCells slice inp out).map (i * 8 + j, ·)
  guard (carryDeps.all fun (i, j) => (carry.lookup (i * 8 + j)).isSome)
  pure { clkQ, setup := setup.1, hold := hold.1, ceSetup := ceSetup.1, ceHold := ceHold.1,
         srSetup := srSetupDS189, srHold := srHoldDS189, mux := maxOf (muxes.map (·.hi)), lut6, lut5,
         carry }

/-! ### Arrival times -/

/-- Arrival, `none` for a constant or no path. -/
abbrev Arr := Option Dl

def addArr (a : Arr) (d : Dl) : Arr := a.map (·.add d)

def joinArr (a b : Arr) : Arr :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some ⟨max x.hi y.hi, min x.lo y.lo, min x.loSlow y.loSlow⟩

/-- Through a cell path: no path (`none` delay) gives no arrival. -/
def via (a : Arr) (d : Option Dl) : Arr :=
  match d with
  | some d => addArr a d
  | none => none

def carryOut : CarryPin → Nat
  | .o0 => 0 | .o1 => 1 | .o2 => 2 | .o3 => 3 | .co0 => 4 | .co1 => 5 | .co2 => 6 | .co3 => 7

/-- Routed connection delay at each input pin from a slice output, by
(index in `d.sites`, pin name). -/
abbrev PinDelays := List ((Nat × String) × Dl)

/-- Arrival at input `pin` of site `i`: the driver's arrival (computed by
`rec`) plus the routed connection's delay. A driver without timed arrival
(a constant or an input pad) needs no connection delay. -/
def arrIn (d : PhysDesign) (pd : PinDelays) (rec : Req → Option Arr) (i : Nat) (pin : String) :
    Option Arr := do
  let s ← d.sites[i]?
  match s.input pin with
  | .const _ => some none
  | .none _ => none
  | src@(.pin _ _) => do
    match ← rec (.src src) with
    | none => pure none
    | a@(some _) => do
      let (_, dl) ← pd.find? fun (k, _) => k.1 == i && k.2 == pin
      pure (addArr a dl)

/-- Arrival times, following `PhysImpl.ev` over the same requests:
`.ffNext i n` is the arrival at the `D` input of flip-flop `n` (0..7).
Structural recursion on the fuel, so that the kernel can evaluate it.
The slice multiplexers without SDF entry (output selector `?OUTMUX`,
flip-flop input selectors `?FFMUX`, `?5FFMUX`) add `mux` to the latest
arrival and nothing to the earliest; for the flip-flop input selectors
`slacks` adds it. -/
def arr (d : PhysDesign) (cd : CellD) (pd : PinDelays) : Nat → Req → Option Arr
  | 0, _ => none
  | _ + 1, .src (.const _) => some none
  | _ + 1, .src (.none _) => none
  | f + 1, .src (.pin i p) => do
    let s ← d.sites[i]?
    match s.siteType with
    | "SLICEL" =>
      match ["AQ", "BQ", "CQ", "DQ"].idxOf? p, ["A", "B", "C", "D"].idxOf? p,
          ["AMUX", "BMUX", "CMUX", "DMUX"].idxOf? p with
      | some n, _, _ => if ffUsed s n then some (some cd.clkQ) else none
      | _, some n, _ => arr d cd pd f (.o6 i n)
      | _, _, some n =>
        let l := letter n
        let a ← if s.has s!"{l}OUTMUX.O6" then arr d cd pd f (.o6 i n)
          else if s.has s!"{l}OUTMUX.O5" then arr d cd pd f (.o5 i n)
          else if s.has s!"{l}OUTMUX.XOR" then arr d cd pd f (.carry i (sumPin n))
          else if s.has s!"{l}OUTMUX.{l}5Q" then
            if ffUsed s (n + 4) then some (some cd.clkQ) else none
          else none
        pure (addArr a ⟨cd.mux, 0, 0⟩)
      | _, _, _ => if p == "COUT" then arr d cd pd f (.carry i .co3) else none
    -- An input pad, read through an ILOGICE3 that `siteOk` allows only as
    -- a pass-through: asynchronous to the clock, so no timed arrival. Its
    -- one reader is the first flip-flop of a synchronizer
    -- (`Machine.syncOk`); that it settles is the metastability assumption.
    | "ILOGICE3" => if p == "O" then some none else none
    | _ => none
  | f + 1, .o6 i n => do
    let s ← d.sites[i]?
    -- an all-0 table gives 0 whatever the inputs (`PhysImpl.ev`)
    if (lutInit s n).all (· == false) then return none
    (cd.lut6.zipIdx).foldlM (fun acc (dl, k) => do
      pure (joinArr acc (addArr (← arrIn d pd (arr d cd pd f) i s!"{letter n}{k + 1}") dl))) none
  | f + 1, .o5 i n => do
    let s ← d.sites[i]?
    if ((lutInit s n).take 32).all (· == false) then return none
    (cd.lut5.zipIdx).foldlM (fun acc (dl, k) => do
      pure (joinArr acc (addArr (← arrIn d pd (arr d cd pd f) i s!"{letter n}{k + 1}") dl))) none
  | f + 1, .carry i pin => do
    let s ← d.sites[i]?
    let out := carryOut pin
    let path (inp : Nat) := cd.carry.lookup (inp * 8 + out)
    let ci ← if s.has "PRECYINIT.CIN" then do pure (via (← arrIn d pd (arr d cd pd f) i "CIN") (path 0))
      else if s.has "PRECYINIT.AX" then do pure (via (← arrIn d pd (arr d cd pd f) i "AX") (path 1))
      else pure none
    -- stages above the output's own are left out, as in `PhysImpl.ev`
    -- (`carry4_stage`); the SDF has no entry from them to it either
    let parts ← ((List.range 4).filter (· ≤ pin.stage)).mapM fun k => do
      let di ← if s.has s!"CARRY4.{letter k}CY0" then arr d cd pd f (.o5 i k)
        else arrIn d pd (arr d cd pd f) i s!"{letter k}X"
      let sv ← arr d cd pd f (.o6 i k)
      pure (joinArr (via di (path (2 + k))) (via sv (path (6 + k))))
    pure (parts.foldl joinArr ci)
  | f + 1, .ffNext i n => do
    let s ← d.sites[i]?
    if n < 4 then
      let l := letter n
      if s.has s!"{l}FFMUX.XOR" then arr d cd pd f (.carry i (sumPin n))
      else if s.has s!"{l}FFMUX.O6" then arr d cd pd f (.o6 i n)
      else if s.has s!"{l}FFMUX.{l}X" then arrIn d pd (arr d cd pd f) i s!"{l}X"
      else none
    else
      let l := letter (n - 4)
      if s.has s!"{l}5FFMUX.IN_A" then arr d cd pd f (.o5 i (n - 4))
      else if s.has s!"{l}5FFMUX.IN_B" then arrIn d pd (arr d cd pd f) i s!"{l}X"
      else none

/-- Delays of all connections driven by slice outputs, keyed by the input
pin's site index in `d` and pin name. -/
def pinDelays (e : Lookup) (te : TLookup) (r : Result) (d : PhysDesign) : Option PinDelays := do
  let fromSlice ← r.conns.filterM fun c => do
    pure ((← PhysCheck.siteData e (c.source.1, c.source.2.1)).siteType == "SLICEL")
  let cts ← fromSlice.mapM (connT e te)
  cts.filterMapM fun c => do
    let sd ← PhysCheck.siteData e (c.conn.input.1, c.conn.input.2.1)
    let pin ← e.name c.conn.input.2.2
    pure ((d.sites.findIdx? fun s => s.tile == sd.tile && s.name == sd.global.name).map
      fun i => ((i, pin), connDelay cts c))

/-- The timed inputs of flip-flop `(i, n)`: `D`, and the slice's `CE` and
`SR` if used, each with its arrival and its (setup, hold) requirement.
An input without timed arrival (a constant or an input pad) is left out. -/
def endpoints (d : PhysDesign) (cd : CellD) (pd : PinDelays) (fuel : Nat) (f : Nat × Nat) :
    Option (List (String × Dl × (Int × Int))) := do
  let s ← d.sites[f.1]?
  let dA ← arr d cd pd fuel (.ffNext f.1 f.2)
  let ceA ← if s.has "CEUSEDMUX" then arrIn d pd (arr d cd pd fuel) f.1 "CE" else pure none
  let srA ← if s.has "SRUSEDMUX" then arrIn d pd (arr d cd pd fuel) f.1 "SR" else pure none
  pure ([("D", dA, (cd.setup, cd.hold)), ("CE", ceA, (cd.ceSetup, cd.ceHold)),
         ("SR", srA, (cd.srSetup, cd.srHold))].filterMap fun (pin, a, req) => a.map (pin, ·, req))

/-- (setup, hold, slow-corner hold) slack of one timed input with arrival
`a` and (setup, hold) requirement `req`. The setup slack also takes off the
`mux` allowance (the `D` input selectors; for `CE` and `SR` it is extra
margin). -/
def slack (cd : CellD) (period : Nat) (a : Dl) (req : Int × Int) : Int × Int × Int :=
  ((period : Int) - (a.hi + cd.mux + req.1), a.lo - req.2, a.loSlow - req.2)

/-- Worst setup slack, worst hold slack (mixing corners) and worst
slow-corner hold slack over all timed inputs of all used flip-flops, in
`tu`, for clock period `period` (in `tu`), with zero clock skew. `none` if the site models refuse the design (`designOk`, which also
makes every used `SR` synchronous and every ILOGICE3 a pass-through), if
some data is missing, or if nothing is timed. -/
def slacks (e : Lookup) (te : TLookup) (r : Result) (d : PhysDesign) (period : Nat) :
    Option (Int × Int × Int) := do
  guard (designOk d)
  let cd ← cellD te
  let pd ← pinDelays e te r d
  let fuel := 8 * d.sites.length + 16
  let eps ← (Phys.flops d).mapM (endpoints d cd pd fuel)
  let per := eps.flatten.map fun (_, a, req) => slack cd period a req
  guard (!per.isEmpty)
  pure (minOf (per.map (·.1)), minOf (per.map (·.2.1)), minOf (per.map (·.2.2)))

end VeryFPGA.TimingCheck
