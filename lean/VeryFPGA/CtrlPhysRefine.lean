/-
Refinement for the routed ctrlblink design (FASM): the configuration nextpnr
produced, decoded through the X-Ray database and the site models, behaves
like `CtrlSpec` for every sequence of input pad levels.

Top-level theorems at the end of this file:
- `ctrl_phys_refines_spec`: at every cycle, the LED pads E11, M10, A10, D12
  have the values the specification gives for LED0..3, with the switch on
  pad B14 and the button on pad P5;
- `ctrl_phys_leds`: the pads, and the same in the words of
  `CtrlSpec.led_run`.

Same structure as `CtrlRefine.lean`; the abstraction comes from nextpnr's
placed netlist (`load_flop_hint`, a hint only).
-/
import VeryFPGA.CtrlPhys
import VeryFPGA.CtrlRefine
import VeryFPGA.FlopHint

namespace VeryFPGA

open CtrlSpec

-- For each flip-flop of the routed design, its bit in `pack`.
load_flop_hint ctrlPhysBitOf for ctrlPhys from "../build/ctrlblink.placed.json"
  "../build/ctrlblink.json" offsets ctrlOffsets

/-- The flip-flop values holding specification state `s`. -/
def ctrlPhysConc (s : State) : List Bool := ctrlPhysBitOf.map (pack s).getLsbD

theorem ctrl_phys_init_ok : ctrlPhysMachine.init = ctrlPhysConc init := by decide

/-- One clock edge of the routed design, with input pad levels `v` (by
package pin), is one step of the specification with `sw = v "B14"`,
`btn = v "P5"`. Checked by `bv_decide`, as for the netlist. -/
theorem ctrl_phys_step_ok (v : String → Bool) (s : State) :
    ctrlPhysMachine.step v (ctrlPhysConc s) = ctrlPhysConc (step (v "B14") (v "P5") s) := by
  simp only [ctrlPhysMachine, ctrlPhysBitOf, ctrlPhysConc, pack, step, settles, dbCycles,
    Machine.step, List.map, Sig.eval, CarryPin.get, Prims.carry4, Prims.fdreNext, Prims.lut, Prims.evens, Prims.odds, List.headD, List.getD_cons_zero, List.getD_cons_succ,
    List.cons.injEq, and_true]
  bv_decide

/-- The LED pads, by LED number (`board/FACTS.md`). -/
def ledPad : Nat → String
  | 0 => "E11" | 1 => "M10" | 2 => "A10" | _ => "D12"

theorem ctrl_phys_out_ok (inp : List Bool) (s : State) (i : Nat) (hi : i < 4) :
    (ctrlPhysMachine.outs.lookup (ledPad i)).map (·.eval inp (ctrlPhysConc s)) =
      some (led i s) := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [ctrlPhysMachine, ctrlPhysBitOf, ctrlPhysConc, pack, led, blink, ledPad,
      List.map, List.lookup, String.reduceBEq, Option.map, Sig.eval, Prims.lut, Prims.evens,
      Prims.odds, List.headD, List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq]
    bv_decide

/-- The switch and button levels of an input sequence, by pad. -/
abbrev swPad (ins : Nat → String → Bool) (n : Nat) : Bool := ins n "B14"
abbrev btnPad (ins : Nat → String → Bool) (n : Nat) : Bool := ins n "P5"

theorem ctrl_phys_run_ok (ins : Nat → String → Bool) (n : Nat) :
    ctrlPhysMachine.run ins n = ctrlPhysConc (run (swPad ins) (btnPad ins) n) := by
  induction n with
  | zero => exact ctrl_phys_init_ok
  | succ n ih =>
    show ctrlPhysMachine.step (ins n) (ctrlPhysMachine.run ins n) =
      ctrlPhysConc (step (ins n "B14") (ins n "P5") (run (swPad ins) (btnPad ins) n))
    rw [ih]
    exact ctrl_phys_step_ok (ins n) _

/-- **Refinement, routed ctrlblink design.** For every sequence of input pad levels
`ins` (`ins n "B14"`: SW3, `ins n "P5"`: BTN3, as sampled at the edge ending
cycle `n`), at every cycle `n`, the pad of LED `i` has the value the
specification gives. -/
theorem ctrl_phys_refines_spec (ins : Nat → String → Bool) (n i : Nat) (hi : i < 4) :
    Phys.outAt ctrlPhys ins (ledPad i) n = some (led i (run (swPad ins) (btnPad ins) n)) := by
  rw [Phys.outAt, physCompile_ctrl, Option.bind_some, Machine.outAt, ctrl_phys_run_ok]
  exact ctrl_phys_out_ok _ _ i hi

/-- **ctrlblink, routed design.** The clock enters at G11; the only other inputs
are B14 (SW3) and P5 (BTN3), the only outputs the LED pads E11, M10, A10,
D12. At cycle `n` the pad of LED `i` is high exactly when the number of
debounced presses of the button so far is `i` modulo 4 and the blink is on:
with the switch two cycles earlier at 1 (down), the second half of each
2^27-cycle period; at 0 (up), of each 2^26-cycle period. -/
theorem ctrl_phys_leds :
    Phys.clockPad ctrlPhys = some "G11" ∧
    Phys.pins ctrlPhys = some (["B14", "P5"], ["M10", "D12", "A10", "E11"]) ∧
    ∀ ins n i, i < 4 →
      (Phys.outAt ctrlPhys ins (ledPad i) n = some true ↔
        presses (swPad ins) (btnPad ins) n % 4 = i ∧
          (if delay2 (swPad ins) n then n % 2 ^ 27 ≥ 2 ^ 26 else n % 2 ^ 26 ≥ 2 ^ 25)) := by
  refine ⟨ctrl_pads.1, ctrl_pads.2, fun ins n i hi => ?_⟩
  rw [ctrl_phys_refines_spec ins n i hi, Option.some.injEq]
  exact led_run _ _ n i hi

end VeryFPGA
