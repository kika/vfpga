/-
The ctrlblink bitstream itself: `build/ctrlblink.bit` decoded into X-Ray features,
its physical wiring computed and its sites grouped, all checked by the
kernel on a certificate made at build time (`load_bit_cert`), then the same
site models as for the FASM. As for blinky (`BlinkyBit.lean`), the kernel
checks that the machine obtained from the bitstream is the very machine
`ctrlPhysMachine` proved correct in `CtrlPhysRefine.lean`.
-/
import VeryFPGA.RouteExcerpt
import VeryFPGA.CtrlPhysRefine

namespace VeryFPGA

open CtrlSpec

-- Long literal lists (3333 set bits, 3636-entry tables).
set_option maxRecDepth 1000000
-- The kernel's evaluation of the checks exceeds the default budget; it is
-- total (structural recursion only), so lifting the budget cannot hang.
set_option maxHeartbeats 0
-- Check the certificate's theorems one after another (`load_bit_cert`).
set_option Elab.async false

load_bit_cert ctrlCert from "../build/ctrlblink.bit" xray "spartan7" "xc7s50" "xc7s50ftgb196-1"

/-- The bitstream as configured sites, grouped by the kernel. -/
noncomputable abbrev ctrlBitPhys : Phys.PhysDesign := ctrlCert.phys

/-- The bitstream's machine is `ctrlPhysMachine`. -/
theorem physCompile_ctrl_bit : Phys.physCompile ctrlBitPhys = some ctrlPhysMachine := by rfl

/-- **Refinement, ctrlblink bitstream.** For every sequence of input pad levels,
at every cycle, the pad of LED `i` of the FPGA configured with
`build/ctrlblink.bit` has the value the specification gives. -/
theorem ctrl_bit_refines_spec (ins : Nat → String → Bool) (n i : Nat) (hi : i < 4) :
    Phys.outAt ctrlBitPhys ins (ledPad i) n = some (led i (run (swPad ins) (btnPad ins) n)) := by
  have h := ctrl_phys_refines_spec ins n i hi
  rw [Phys.outAt, physCompile_ctrl] at h
  rw [Phys.outAt, physCompile_ctrl_bit]
  exact h

/-- **ctrlblink, bitstream.** In the FPGA configured with `build/ctrlblink.bit`:
the clock enters at G11; the only other inputs are B14 (SW3) and P5
(BTN3), the only outputs the LED pads E11, M10, A10, D12 (LED0..3). For
every sequence of input levels, at cycle `n` the pad of LED `i` is high
exactly when the number of debounced presses of the button so far is `i`
modulo 4 and the blink is on: with the switch two cycles earlier at 1
(down), the second half of each 2^27-cycle period (1.34 s at 100 MHz); at
0 (up), of each 2^26-cycle period (0.67 s). Debouncing: `CtrlSpec.db_follows`,
`CtrlSpec.db_change_stable`. -/
theorem ctrl_bit_leds :
    Phys.clockPad ctrlBitPhys = some "G11" ∧
    Phys.pins ctrlBitPhys = some (["B14", "P5"], ["M10", "D12", "A10", "E11"]) ∧
    ∀ ins n i, i < 4 →
      (Phys.outAt ctrlBitPhys ins (ledPad i) n = some true ↔
        presses (swPad ins) (btnPad ins) n % 4 = i ∧
          (if delay2 (swPad ins) n then n % 2 ^ 27 ≥ 2 ^ 26 else n % 2 ^ 26 ≥ 2 ^ 25)) := by
  refine ⟨by decide, by decide, fun ins n i hi => ?_⟩
  rw [ctrl_bit_refines_spec ins n i hi, Option.some.injEq]
  exact led_run _ _ n i hi

end VeryFPGA
