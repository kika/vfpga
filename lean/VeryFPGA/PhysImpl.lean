/-
The meaning of a routed design (`Phys.PhysDesign`) as a synchronous machine,
the same `Machine` type as for the Yosys netlist (`Impl.lean`).

This is the trusted model of the configured silicon, as far as blinky and
ctrlblink use it. Every site feature and tile feature must be one this file knows;
anything else makes `physCompile` return `none`, so no theorem about the
design can be proved.

Sources for the meaning of each feature (see TRUST.md for the details):
- prjxray fuzzer notes (011-clb-ffconfig, 013-clb-ncy0, 014-clb-ffsrcemux,
  015-clb-nffmux, 017-clb-precyinit): `ZINI`, `ZRST`, `FFSYNC`,
  `CEUSEDMUX`, `SRUSEDMUX`, `?CY0`, `PRECYINIT.*`. In FASM a listed feature
  means its bits are 1, an unlisted one 0.
- AMD UG474 (CLB) for the slice structure the features configure: the LUT
  `O6`/`O5` outputs, the carry chain inputs, the flip-flop input selector,
  and that slice outputs `A`..`D` carry `O6`.
- prjxray fuzzer notes 012-clb-n5ffmux (`?5FFMUX.IN_A` = `O5`,
  `IN_B` = the bypass pin `?X`), 015-clb-nffmux and 016-clb-noutmux (names
  of the `?FFMUX` and `?OUTMUX` choices only), 011-clb-ffconfig (`ZINI`,
  `ZRST` per flip-flop including `A5FF`..`D5FF`); UG474 for what each
  choice selects.
- Feature names only, with no prjxray documentation: the output logic
  (`OMUX.D1`, `OQUSED`, `OSERDES.DATA_RATE_TQ.BUF`), `ZINV_*` meaning "not
  inverted", the clock buffers and the IO settings.

What it models:
- SLICEL: four LUTs (`O6` six-input, `O5` the lower half, five-input), the
  CARRY4 with its carry-in selector `PRECYINIT` and its `DI` selectors
  `?CY0`, eight flip-flops: `AFF`..`DFF` with `D` from the carry XOR, the
  LUT `O6` or the bypass pin `?X`, and `A5FF`..`D5FF` with `D` from the LUT
  `O5` or `?X`; the output selectors `?OUTMUX` (`O5`, `O6`, carry XOR,
  `?5FF`) onto the `AMUX`..`DMUX` pins.
- OLOGICE3 in bypass: `OQ = D1`, `TQ = T1` (inverted unless `ZINV_T1`).
- Output pads: IOBs with the output settings of the constraint files; the
  level is the `O` input, and the tristate input `T` must be the constant 0.
  Machine outputs are named by package pin.
- Input pads: IOBs with the input settings, other than the clock pad;
  each read through an ILOGICE3 in the same pass-through configuration as
  the clock (`O` = the pad level). Machine inputs are named by package pin.

What it only checks (decision of 2026-11-10: structure, not semantics):
- the clock: every used slice `CLK` comes from one BUFHCE, fed by one
  BUFGCTRL selecting its `I0`, fed by one ILOGICE3, fed by the clock pad;
  each buffer is in a pass-through configuration;
- IO electrical settings: exactly the allow-list of `board/astria.xdc` and
  `board/ctrlblink.xdc` (the same settings);
- clock network enables in clock tiles: an allow-list.
-/
import VeryFPGA.Phys
import VeryFPGA.Impl

namespace VeryFPGA.Phys

def PSite.has (s : PSite) (f : String) : Bool := s.features.contains f

def PSite.input (s : PSite) (pin : String) : Src :=
  (s.inputs.lookup pin).getD (.none s!"no pin {pin}")

def PSite.word (s : PSite) (w : String) : Option (List Bool) := s.words.lookup w

/-- Slice letters A..D for LUT, flip-flop and carry stage 0..3. -/
def letter : Nat → String
  | 0 => "A" | 1 => "B" | 2 => "C" | _ => "D"

/-- Flip-flop `n` of a slice: 0..3 `AFF`..`DFF`, 4..7 `A5FF`..`D5FF`
(UG474: the second flip-flop of each LUT). -/
def ffName (n : Nat) : String :=
  if n < 4 then s!"{letter n}FF" else s!"{letter (n - 4)}5FF"

/-! ### Allow-lists -/

/-- The modelled `?OUTMUX` choices of letter `n`. -/
def outMuxChoices (n : Nat) : List String :=
  let l := letter n
  [s!"{l}OUTMUX.O5", s!"{l}OUTMUX.O6", s!"{l}OUTMUX.XOR", s!"{l}OUTMUX.{l}5Q"]

/-- The `D` sources of flip-flop `n` (0..7). -/
def dChoices (n : Nat) : List String :=
  if n < 4 then
    let l := letter n
    [s!"{l}FFMUX.XOR", s!"{l}FFMUX.O6", s!"{l}FFMUX.{l}X"]
  else
    let l := letter (n - 4)
    [s!"{l}5FFMUX.IN_A", s!"{l}5FFMUX.IN_B"]

def sliceFeatures : List String :=
  ["FFSYNC", "NOCLKINV", "CEUSEDMUX", "SRUSEDMUX",
   "PRECYINIT.CIN", "PRECYINIT.AX", "PRECYINIT.C1"] ++
  ((List.range 4).flatMap fun n =>
    let l := letter n
    [s!"{l}FF.ZINI", s!"{l}FF.ZRST", s!"{l}FFMUX.XOR", s!"{l}FFMUX.O6", s!"CARRY4.{l}CY0",
     s!"{l}FFMUX.{l}X", s!"{l}5FF.ZINI", s!"{l}5FF.ZRST", s!"{l}5FFMUX.IN_A", s!"{l}5FFMUX.IN_B"] ++
    outMuxChoices n)

def ologicFeatures : List String := ["OMUX.D1", "OQUSED", "OSERDES.DATA_RATE_TQ.BUF", "ZINV_T1"]

/-- Input pads, including the clock pad: LVCMOS33 input, input only, no
pull (`board/astria.xdc`, `board/ctrlblink.xdc`). -/
def inPadFeatures : List String :=
  ["LVCMOS25_LVCMOS33_LVTTL.IN",
   "LVCMOS12_LVCMOS15_LVCMOS18_LVCMOS25_LVCMOS33_LVDS_25_LVTTL_SSTL135_SSTL15_TMDS_33.IN_ONLY",
   "PULLTYPE.NONE"]

/-- Output pads: LVCMOS33 output, 12 mA, slow slew, no pull
(`board/astria.xdc`, `board/ctrlblink.xdc`). -/
def outPadFeatures : List String :=
  ["LVCMOS33_LVTTL.DRIVE.I12_I16",
   "LVCMOS12_LVCMOS15_LVCMOS18_LVCMOS25_LVCMOS33_LVTTL_SSTL135_SSTL15.SLEW.SLOW",
   "PULLTYPE.NONE"]

/-- Clock network enables in the clock tiles (`HCLK_CMT`, `HCLK_R`,
`CLK_HROW_*`, `CLK_BUFG_REBUF`). They switch on buffers along the clock
route and carry no logic. `CLK_HROW_CK_IN_L1_ACTIVE` added for ctrlblink
(its clock enters the row buffer on input L1, blinky's on L3). -/
def clockTileFeatures : List String :=
  ["HCLK_CMT_CCIO0_ACTIVE", "HCLK_CMT_CCIO0_USED", "HCLK_CMT_CK_BUFHCLK0_USED",
   "ENABLE_BUFFER.HCLK_CK_BUFHCLK0", "CLK_HROW_R_CK_GCLK0_ACTIVE", "CLK_HROW_CK_IN_L3_ACTIVE",
   "CLK_HROW_CK_IN_L1_ACTIVE", "GCLK0_ENABLE_ABOVE", "GCLK0_ENABLE_BELOW"]

/-- Same elements, ignoring order and repetition. -/
def sameSet (a b : List String) : Bool := a.all b.contains && b.all a.contains

/-- Is flip-flop `n` (0..7) of slice `s` used, i.e. configured at all? -/
def ffUsed (s : PSite) (n : Nat) : Bool :=
  s.has s!"{ffName n}.ZINI" || s.has s!"{ffName n}.ZRST" || (dChoices n).any s.has

def siteOk (s : PSite) : Bool :=
  match s.siteType with
  | "SLICEL" =>
    s.features.all sliceFeatures.contains &&
    s.words.all (fun (w, bits) => w ∈ ["ALUT.INIT", "BLUT.INIT", "CLUT.INIT", "DLUT.INIT"] &&
      bits.length == 64) &&
    -- at most one carry-in selection
    (["PRECYINIT.CIN", "PRECYINIT.AX", "PRECYINIT.C1"].filter s.has).length ≤ 1 &&
    -- a used flip-flop has exactly one D source
    (List.range 8).all (fun n => !ffUsed s n || ((dChoices n).filter s.has).length == 1) &&
    -- at most one choice per output selector
    (List.range 4).all (fun n => ((outMuxChoices n).filter s.has).length ≤ 1) &&
    -- a used reset must be synchronous to 0 (FDRE)
    (!s.has "SRUSEDMUX" || (s.has "FFSYNC" &&
      (List.range 8).all (fun n => !ffUsed s n || s.has s!"{ffName n}.ZRST"))) &&
    -- flip-flops clock on the rising edge: `CLKINV` (one positive bit) is
    -- absent. `NOCLKINV` is the same bit cleared, carries no information,
    -- and is accepted but not required (a decoded bitstream never lists it).
    -- `CLKINV` is also outside `sliceFeatures`; this states the reason.
    !s.has "CLKINV"
  | "OLOGICE3" => s.features.all ologicFeatures.contains && s.words.isEmpty
  | "ILOGICE3" => s.features.all (· ∈ ["ZINV_D"]) && s.words.isEmpty
  | "IDELAYE2" => s.features.all (· ∈ ["IDELAY_TYPE_FIXED"]) && s.words.isEmpty
  | "IOB33" | "IOB33M" | "IOB33S" =>
    -- a pad with no features is unconfigured and assumed not to drive
    (s.features.isEmpty || sameSet s.features inPadFeatures ||
      sameSet s.features outPadFeatures) && s.words.isEmpty
  | "BUFGCTRL" =>
    s.features.all (· ∈ ["IN_USE", "IS_IGNORE1_INVERTED", "ZINV_CE0", "ZINV_S0"]) &&
    s.words.isEmpty
  | "BUFHCE" => s.features.all (· ∈ ["IN_USE", "ZINV_CE"]) && s.words.isEmpty
  | _ => false

def designOk (d : PhysDesign) : Bool :=
  d.sites.all siteOk && d.tileFeatures.all (clockTileFeatures.contains ·.2)

/-! ### Flip-flops -/

/-- Every used flip-flop as `(site index, letter 0..3)`, in site order. Its
position in this list is its index in the machine state. -/
def flops (d : PhysDesign) : List (Nat × Nat) :=
  d.sites.zipIdx.flatMap fun (s, i) =>
    if s.siteType == "SLICEL" then (List.range 8).filter (ffUsed s) |>.map (i, ·) else []

/-- Power-up value: `ZINI` set means 0 (011-clb-ffconfig). -/
def ffInit (d : PhysDesign) (f : Nat × Nat) : Bool :=
  match d.sites[f.1]? with
  | some s => !s.has s!"{ffName f.2}.ZINI"
  | none => false

/-! ### Pins between sites -/

/-- The constant driving input `pin` of `s`, if it is a constant. -/
def constIn (s : PSite) (pin : String) : Option Bool :=
  match s.input pin with
  | .const b => some b
  | _ => none

/-- Index of the site driving `pin` of `s` through its output `out`. -/
def driverIdx (s : PSite) (pin out : String) : Option Nat :=
  match s.input pin with
  | .pin j p => if p == out then some j else none
  | _ => none

/-! ### Signals -/

/-- What to compute. -/
inductive Req where
  /-- the value driving an input pin -/
  | src (s : Src)
  /-- `O6` of LUT `n` of slice `i` -/
  | o6 (i n : Nat)
  /-- `O5` of LUT `n` of slice `i` -/
  | o5 (i n : Nat)
  /-- an output of the CARRY4 of slice `i` -/
  | carry (i : Nat) (pin : CarryPin)
  /-- the next value of flip-flop `n` (0..7) of slice `i` -/
  | ffNext (i n : Nat)

/-- The stage of a carry output: `O[k]` and `CO[k]` are stage `k`. -/
def _root_.VeryFPGA.CarryPin.stage : CarryPin → Nat
  | .o0 | .co0 => 0
  | .o1 | .co1 => 1
  | .o2 | .co2 => 2
  | .o3 | .co3 => 3

/-- A carry output of stage `k` depends only on the carry-in and the `DI`
and `S` inputs of stages `0..k`: setting the inputs of higher stages to 0
does not change it. This justifies `ev` leaving them out. `cases pin`
splits into the eight outputs; `simp` unfolds `Prims.carry4`, after which
both sides are the same formula. -/
theorem carry4_stage (pin : CarryPin) (ci cy d0 d1 d2 d3 s0 s1 s2 s3 : Bool) :
    pin.get (Prims.carry4 ci cy d0 d1 d2 d3 s0 s1 s2 s3) =
      pin.get (Prims.carry4 ci cy d0 (if pin.stage < 1 then false else d1)
        (if pin.stage < 2 then false else d2) (if pin.stage < 3 then false else d3) s0
        (if pin.stage < 1 then false else s1) (if pin.stage < 2 then false else s2)
        (if pin.stage < 3 then false else s3)) := by
  cases pin <;> simp [Prims.carry4, CarryPin.get, CarryPin.stage]

def sumPin : Nat → CarryPin
  | 0 => .o0 | 1 => .o1 | 2 => .o2 | _ => .o3

/-- The truth table of LUT `n` of slice `s`. A LUT whose table is all 0 has
no `INIT` feature (a FASM feature that is not listed has all its bits 0,
and the bitstream decoder lists a multi-bit feature only if one of its bits
is set), e.g. an unused LUT whose `O6` still feeds a carry stage. -/
def lutInit (s : PSite) (n : Nat) : List Bool :=
  (s.word s!"{letter n}LUT.INIT").getD (List.replicate 64 false)

/-- Compute a signal as a `Sig` over flip-flop outputs and inputs. `fuel`
bounds the number of steps; running out means a loop. `fl` is `flops d`,
`ip` the input pads (`inputPads`): `Sig.input k` is the pad `ip[k]`. Every
case not modelled gives `none`. -/
def ev (d : PhysDesign) (fl : List (Nat × Nat)) (ip : List Nat) : Nat → Req → Option Sig
  | 0, _ => none
  | _ + 1, .src (.const b) => some (.const b)
  | _ + 1, .src (.none _) => none
  | f + 1, .src (.pin i p) => do
    let s ← d.sites[i]?
    match s.siteType with
    | "SLICEL" =>
      -- `List.idxOf? x l`: position of `x` in `l`, if present
      match ["AQ", "BQ", "CQ", "DQ"].idxOf? p, ["A", "B", "C", "D"].idxOf? p,
          ["AMUX", "BMUX", "CMUX", "DMUX"].idxOf? p with
      | some n, _, _ => if ffUsed s n then some (.flop (← fl.idxOf? (i, n))) else none
      | _, some n, _ => ev d fl ip f (.o6 i n)
      | _, _, some n =>
        -- the output selector (016-clb-noutmux, UG474)
        let l := letter n
        if s.has s!"{l}OUTMUX.O6" then ev d fl ip f (.o6 i n)
        else if s.has s!"{l}OUTMUX.O5" then ev d fl ip f (.o5 i n)
        else if s.has s!"{l}OUTMUX.XOR" then ev d fl ip f (.carry i (sumPin n))
        else if s.has s!"{l}OUTMUX.{l}5Q" then
          if ffUsed s (n + 4) then some (.flop (← fl.idxOf? (i, n + 4))) else none
        else none
      | _, _, _ => if p == "COUT" then ev d fl ip f (.carry i .co3) else none
    | "OLOGICE3" =>
      if p == "OQ" && s.has "OMUX.D1" && s.has "OQUSED" then ev d fl ip f (.src (s.input "D1"))
      else if p == "TQ" && s.has "OSERDES.DATA_RATE_TQ.BUF" then do
        let t ← ev d fl ip f (.src (s.input "T1"))
        if s.has "ZINV_T1" then some t else some (.inv t)
      else none
    | "ILOGICE3" =>
      -- an input pad read through the ILOGICE3 in the same pass-through
      -- configuration as the clock (`clockPadIdx`): `D` not inverted, `D`
      -- and, through the IDELAYE2, `DDLY` both from the pad
      if p == "O" && s.has "ZINV_D" then do
        let pad ← driverIdx s "D" "I"
        let dl ← driverIdx s "DDLY" "DATAOUT"
        let sd ← d.sites[dl]?
        guard (sd.siteType == "IDELAYE2" && driverIdx sd "IDATAIN" "I" == some pad)
        some (.input (← ip.idxOf? pad))
      else none
    | _ => none
  | f + 1, .o6 i n => do
    let s ← d.sites[i]?
    let init := lutInit s n
    -- an all-0 table gives 0 whatever the inputs, which may be unrouted
    if init.all (· == false) then return .const false
    let a (k : Nat) := ev d fl ip f (.src (s.input s!"{letter n}{k}"))
    return .lut6 init (← a 1) (← a 2) (← a 3) (← a 4) (← a 5) (← a 6)
  | f + 1, .o5 i n => do
    let s ← d.sites[i]?
    let init := lutInit s n
    if (init.take 32).all (· == false) then return .const false
    let a (k : Nat) := ev d fl ip f (.src (s.input s!"{letter n}{k}"))
    return .lut5 (init.take 32) (← a 1) (← a 2) (← a 3) (← a 4) (← a 5)
  | f + 1, .carry i pin => do
    let s ← d.sites[i]?
    -- carry into stage 0 (017-clb-precyinit; no feature means C0 = 0)
    let ci ← if s.has "PRECYINIT.CIN" then ev d fl ip f (.src (s.input "CIN"))
      else if s.has "PRECYINIT.AX" then ev d fl ip f (.src (s.input "AX"))
      else if s.has "PRECYINIT.C1" then some (.const true)
      else some (.const false)
    -- DI of stage n: O5 if ?CY0 is set, else the bypass pin ?X (013-clb-ncy0).
    -- Stages above the one `pin` belongs to do not affect it
    -- (`carry4_stage`) and are left out as 0: their LUTs may compute
    -- unrelated functions that depend on this very output.
    let di (n : Nat) := if pin.stage < n then some (.const false)
      else if s.has s!"CARRY4.{letter n}CY0" then ev d fl ip f (.o5 i n)
      else ev d fl ip f (.src (s.input s!"{letter n}X"))
    -- S of stage n is O6 of LUT n (UG474)
    let si (n : Nat) := if pin.stage < n then some (.const false) else ev d fl ip f (.o6 i n)
    return .carry4 pin ci (.const false) (← di 0) (← di 1) (← di 2) (← di 3)
      (← si 0) (← si 1) (← si 2) (← si 3)
  | f + 1, .ffNext i n => do
    let s ← d.sites[i]?
    -- D: for AFF..DFF the carry XOR, O6 or the bypass pin (015-clb-nffmux);
    -- for A5FF..D5FF O5 (`IN_A`) or the bypass pin (`IN_B`, 012-clb-n5ffmux)
    let dIn ← if n < 4 then
        let l := letter n
        if s.has s!"{l}FFMUX.XOR" then ev d fl ip f (.carry i (sumPin n))
        else if s.has s!"{l}FFMUX.O6" then ev d fl ip f (.o6 i n)
        else if s.has s!"{l}FFMUX.{l}X" then ev d fl ip f (.src (s.input s!"{l}X"))
        else none
      else
        let l := letter (n - 4)
        if s.has s!"{l}5FFMUX.IN_A" then ev d fl ip f (.o5 i (n - 4))
        else if s.has s!"{l}5FFMUX.IN_B" then ev d fl ip f (.src (s.input s!"{l}X"))
        else none
    -- CE and SR: from the pins only if CEUSEDMUX / SRUSEDMUX
    -- (014-clb-ffsrcemux); shared by all eight flip-flops of the slice
    let r ← if s.has "SRUSEDMUX" then ev d fl ip f (.src (s.input "SR")) else some (.const false)
    let ce ← if s.has "CEUSEDMUX" then ev d fl ip f (.src (s.input "CE")) else some (.const true)
    return .fdre r ce dIn (.flop (← fl.idxOf? (i, n)))

/-! ### Clock structure and pads -/

/-- The index of the clock pad, if the clock structure is as required:
every used slice `CLK` <- BUFHCE `O` (in use, `CE` effectively 1)
<- BUFGCTRL `O` (in use, selecting `I0`: `S0` and `CE0` effectively 1, not
both `S1` and `CE1`) <- ILOGICE3 `O` (`D` not inverted; `D` and, through the
IDELAYE2, `DDLY` both from the pad) <- the clock pad. `ZINV_X` set means `X`
is not inverted. -/
def clockPadIdx (d : PhysDesign) : Option Nat := do
  let slices := (flops d).map (·.1) |>.eraseDups
  let bufhs ← slices.mapM fun i => do driverIdx (← d.sites[i]?) "CLK" "O"
  let h ← match bufhs.eraseDups with
    | [h] => some h
    | _ => none
  let bh ← d.sites[h]?
  guard (bh.siteType == "BUFHCE" && bh.has "IN_USE")
  let ce ← constIn bh "CE"
  guard (if bh.has "ZINV_CE" then ce else !ce)
  let g ← driverIdx bh "I" "O"
  let bg ← d.sites[g]?
  guard (bg.siteType == "BUFGCTRL" && bg.has "IN_USE")
  let eff (pin : String) : Option Bool := do
    let v ← constIn bg pin
    some (if bg.has s!"ZINV_{pin}" then v else !v)
  guard ((← eff "S0") && (← eff "CE0") && !((← eff "S1") && (← eff "CE1")))
  let il ← driverIdx bg "I0" "O"
  let si ← d.sites[il]?
  guard (si.siteType == "ILOGICE3" && si.has "ZINV_D")
  let pad ← driverIdx si "D" "I"
  let dl ← driverIdx si "DDLY" "DATAOUT"
  let sd ← d.sites[dl]?
  guard (sd.siteType == "IDELAYE2" && driverIdx sd "IDATAIN" "I" == some pad)
  let sp ← d.sites[pad]?
  guard (sameSet sp.features inPadFeatures)
  return pad

/-- The package pin of the clock pad. -/
def clockPad (d : PhysDesign) : Option String := do (← d.sites[← clockPadIdx d]?).packagePin

/-- The input pads: every site with the input settings except the clock
pad, in site order. -/
def inputPads (d : PhysDesign) (clk : Nat) : List Nat :=
  d.sites.zipIdx.filterMap fun (s, i) =>
    if sameSet s.features inPadFeatures && i != clk then some i else none

/-- The output pads: every site with the output settings, in site order. -/
def outputPads (d : PhysDesign) : List Nat :=
  d.sites.zipIdx.filterMap fun (s, i) =>
    if sameSet s.features outPadFeatures then some i else none

/-! ### The machine -/

def physCompile (d : PhysDesign) : Option Machine := do
  guard (designOk d)
  let clk ← clockPadIdx d
  let ip := inputPads d clk
  let fl := flops d
  let fuel := 8 * d.sites.length + 16
  let next ← fl.mapM fun (i, n) => ev d fl ip fuel (.ffNext i n)
  let outs ← (outputPads d).mapM fun i => do
    let pad ← d.sites[i]?
    let out ← ev d fl ip fuel (.src (pad.input "O"))
    -- an output pad must drive: its tristate input is the constant 0
    let t ← ev d fl ip fuel (.src (pad.input "T"))
    guard (t.closed && !t.eval [] [])
    return (← pad.packagePin, out)
  let inputs ← ip.mapM fun i => do (← d.sites[i]?).packagePin
  let m : Machine := { inputs, init := fl.map (ffInit d), next, outs }
  -- each input read once, by a flip-flop (`Machine.syncOk`)
  guard m.syncOk
  return m

/-- Level of the output pad at package pin `pin` of routed design `d` during
clock cycle `n`, with input pad levels `ins` (by package pin); `none` if the
model does not accept the design or there is no such output pad. -/
def outAt (d : PhysDesign) (ins : Nat → String → Bool) (pin : String) (n : Nat) :
    Option Bool :=
  (physCompile d).bind (·.outAt ins pin n)

/-- The package pins of the design's input and output pads (not the clock),
if the model accepts it. -/
def pins (d : PhysDesign) : Option (List String × List String) :=
  (physCompile d).map fun m => (m.inputs, m.outs.map (·.1))

end VeryFPGA.Phys
