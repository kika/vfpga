/-
Refinement for the ctrlblink netlist: the netlist Yosys produced behaves
like `CtrlSpec`, for every sequence of input levels.

Top-level theorems at the end of this file:
- `ctrl_netlist_refines_spec`: at every cycle, each LED port has the value
  the specification gives, for every input sequence.
- `ctrl_netlist_leds`: the same in the words of `CtrlSpec.led_run` (presses
  modulo 4, blink period by switch).

Same structure as `Refine.lean`, with inputs:
1. the machine as a kernel-checked literal (`ctrlMachine`);
2. an abstraction: `ctrlConc s` is the flop vector that holds the
   specification state `s`;
3. three lemmas: initial states match, one step matches for every input
   value, outputs match; the step lemma is checked by `bv_decide`;
4. induction over cycles.
-/
import VeryFPGA.CtrlBlink
import VeryFPGA.CtrlSpec
import VeryFPGA.Impl
import VeryFPGA.DefByEval

namespace VeryFPGA

open CtrlSpec

/-! ### The specification state as one bit vector -/

/-- All 55 bits of a specification state in one vector, so that each flop
can be named by one bit position. `x ++ y` puts `x` above `y`;
`BitVec.ofBool b` is the one-bit vector holding `b`. From bit 0 up: `cnt`
(0..26), `swM` 27, `swS` 28, `btnM` 29, `btnS` 30, `db` 31, `dbc` (32..52),
`sel` (53..54). -/
def pack (s : State) : BitVec 55 :=
  s.sel ++ s.dbc ++ BitVec.ofBool s.db ++ BitVec.ofBool s.btnS ++ BitVec.ofBool s.btnM ++
    BitVec.ofBool s.swS ++ BitVec.ofBool s.swM ++ s.cnt

/-- Where each Yosys register starts in `pack`. -/
def ctrlOffsets : List (String × Nat) :=
  [("cnt", 0), ("sw_m", 27), ("sw_s", 28), ("btn_m", 29), ("btn_s", 30), ("db", 31),
   ("dbc", 32), ("sel", 53)]

/-- For each flop, its bit in `pack`, found from the Yosys register name its
output carries. `List.findSome?` returns the first `some` result. This only
steers the proof; if it were wrong the proof would fail. -/
def packBits (nl : Netlist) : List Nat :=
  (flops nl).map fun f =>
    (ctrlOffsets.findSome? fun (name, off) =>
      (nl.names.lookup name).bind fun bus => (bus.idxOf? f.q).map (off + ·)).getD 0

/-! ### 1. The machine as a literal -/

def_by_eval ctrlMachine : Machine := (compile ctrlNetlist).getD default

/-- The netlist is well formed (including: each input is read once, by a
flop) and its machine is `ctrlMachine`. Checked by the kernel. -/
theorem compile_ctrl : compile ctrlNetlist = some ctrlMachine := by rfl

/-! ### 2. The abstraction -/

def_by_eval ctrlBitOf : List Nat := packBits ctrlNetlist

/-- The flop vector holding specification state `s`. -/
def ctrlConc (s : State) : List Bool := ctrlBitOf.map (pack s).getLsbD

/-! ### 3. The three lemmas -/

theorem ctrl_init_ok : ctrlMachine.init = ctrlConc init := by decide

/-- One clock edge of the netlist, with input levels `v`, is one step of the
specification with `sw = v "sw"`, `btn = v "btn"`. `simp only` unfolds the
machine, the specification step and `pack`; `bv_decide` proves the result
for all states and input values. -/
theorem ctrl_step_ok (v : String → Bool) (s : State) :
    ctrlMachine.step v (ctrlConc s) = ctrlConc (step (v "sw") (v "btn") s) := by
  simp only [ctrlMachine, ctrlBitOf, ctrlConc, pack, step, settles, dbCycles, Machine.step, List.map,
    Sig.eval, CarryPin.get, Prims.carry4, Prims.fdreNext, Prims.inv, Prims.lut, Prims.evens,
    Prims.odds, List.headD, List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq,
    and_true]
  bv_decide

/-- The four LED ports, by number. -/
def ledPort : Nat → String
  | 0 => "led0" | 1 => "led1" | 2 => "led2" | _ => "led3"

/-- LED port `i` shows `led i`, whatever the input levels. `List.lookup`
finds the entry with the given name. -/
theorem ctrl_out_ok (inp : List Bool) (s : State) (i : Nat) (hi : i < 4) :
    (ctrlMachine.outs.lookup (ledPort i)).map (·.eval inp (ctrlConc s)) = some (led i s) := by
  -- `match` on `i` gives the four cases (and the impossible rest)
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    -- `String.reduceBEq` decides equality of two string literals
    simp only [ctrlMachine, ctrlBitOf, ctrlConc, pack, led, blink, ledPort, List.map,
      List.lookup, String.reduceBEq, Option.map, Sig.eval, Prims.lut, Prims.evens, Prims.odds, List.headD,
      List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq]
    bv_decide

/-! ### 4. Induction over cycles -/

/-- The switch and button levels of an input sequence. -/
abbrev swOf (ins : Nat → String → Bool) (n : Nat) : Bool := ins n "sw"
abbrev btnOf (ins : Nat → String → Bool) (n : Nat) : Bool := ins n "btn"

theorem ctrl_run_ok (ins : Nat → String → Bool) (n : Nat) :
    ctrlMachine.run ins n = ctrlConc (run (swOf ins) (btnOf ins) n) := by
  induction n with
  | zero => exact ctrl_init_ok
  | succ n ih =>
    show ctrlMachine.step (ins n) (ctrlMachine.run ins n) =
      ctrlConc (step (ins n "sw") (ins n "btn") (run (swOf ins) (btnOf ins) n))
    rw [ih]
    exact ctrl_step_ok (ins n) _

/-! ### Top-level theorems -/

/-- **Refinement, ctrlblink netlist.** For every sequence of input levels `ins`
(`ins n "sw"`, `ins n "btn"`: the levels sampled at the edge ending cycle
`n`), at every cycle `n`, LED port `i` of the netlist has the value the
specification gives. -/
theorem ctrl_netlist_refines_spec (ins : Nat → String → Bool) (n i : Nat) (hi : i < 4) :
    Impl.outAt ctrlNetlist ins (ledPort i) n =
      some (led i (run (swOf ins) (btnOf ins) n)) := by
  rw [Impl.outAt, compile_ctrl, Option.bind_some, Machine.outAt, ctrl_run_ok]
  exact ctrl_out_ok _ _ i hi

/-- **ctrlblink netlist behaviour.** LED port `i` (0..3) of the netlist is high at
cycle `n` exactly when the number of debounced presses so far
(`CtrlSpec.presses`) is `i` modulo 4 and the blink is on: with the switch
two cycles earlier at 1, the second half of each 2^27-cycle period; at 0,
of each 2^26-cycle period. -/
theorem ctrl_netlist_leds (ins : Nat → String → Bool) (n i : Nat) (hi : i < 4) :
    Impl.outAt ctrlNetlist ins (ledPort i) n = some true ↔
      presses (swOf ins) (btnOf ins) n % 4 = i ∧
        (if delay2 (swOf ins) n then n % 2 ^ 27 ≥ 2 ^ 26 else n % 2 ^ 26 ≥ 2 ^ 25) := by
  rw [ctrl_netlist_refines_spec ins n i hi, Option.some.injEq]
  exact led_run _ _ n i hi

end VeryFPGA
