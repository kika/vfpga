/-
The bitstream itself: `build/blinky.bit` decoded into X-Ray
features, its physical wiring computed and its sites grouped, all checked
by the kernel on a certificate made at build time (`load_bit_cert`,
`RouteExcerpt.lean`); then the same site models as for the FASM.

The kernel checks that the machine obtained from the bitstream is the very
machine `physMachine` proved correct in `PhysRefine.lean`; so the routed
design's theorem holds for the bitstream, with no second SAT proof.
-/
import VeryFPGA.RouteExcerpt
import VeryFPGA.PhysRefine

namespace VeryFPGA

-- The certificate has long lists (1338 set bits, 3700-entry tables); a
-- literal list is a term nested as deep as the list is long.
set_option maxRecDepth 1000000
-- The kernel's evaluation of the checks exceeds the default budget (the
-- decode alone: 37 s and 10 GB peak, 2026-11-11). The evaluation is total
-- (structural recursion only), so lifting the budget cannot hang.
set_option maxHeartbeats 0
-- Check the certificate's theorems one after another, not all at once in
-- the background: their memory would add up (`load_bit_cert`).
set_option Elab.async false

-- The certificate, and the decoded features, routing and grouped design
-- with their kernel-checked equations `blinkyCert.decoded_eq`,
-- `blinkyCert.route_eq` and `blinkyCert.phys_eq`.
load_bit_cert blinkyCert from "../build/blinky.bit" xray "spartan7" "xc7s50" "xc7s50ftgb196-1"

/-- The bitstream's features. -/
noncomputable abbrev blinkyBit : List XRay.Feature := blinkyCert.decoded.1

/-- The bitstream as configured sites, grouped by the kernel. -/
noncomputable abbrev blinkyBitPhys : Phys.PhysDesign := blinkyCert.phys

/-- The bitstream's machine is `physMachine`. `rfl` asks the kernel to
evaluate `physCompile` on the design decoded from the bits. -/
theorem physCompile_bit : Phys.physCompile blinkyBitPhys = some physMachine := by rfl

/-- **Refinement, bitstream.** At every clock cycle `n`, the LED pad of the
FPGA configured with `build/blinky.bit` has the value the specification
gives. -/
theorem bit_refines_spec (ins : Nat → String → Bool) (n : Nat) :
    Phys.outAt blinkyBitPhys ins "E11" n = some (Spec.led (Spec.run n)) := by
  -- `Phys.outAt d ins "E11" n` is `(physCompile d).bind (·.outAt ins "E11" n)`;
  -- both designs compile to `physMachine`, so the routed design's theorem
  -- applies.
  have h := phys_refines_spec ins n
  rw [Phys.outAt, physCompile_blinky] at h
  rw [Phys.outAt, physCompile_bit]
  exact h

/-- **Blinky, bitstream.** In the FPGA configured with `build/blinky.bit`,
the clock enters at package pin G11, there are no input pads, the only
output pad is package pin E11, and that pad is high at cycle `n` exactly
when `n mod 2^27 ≥ 2^26`. LED0 is active high (`board/FACTS.md`). -/
theorem bit_blinks :
    Phys.clockPad blinkyBitPhys = some "G11" ∧ Phys.pins blinkyBitPhys = some ([], ["E11"]) ∧
    ∀ ins n, Phys.outAt blinkyBitPhys ins "E11" n = some true ↔
      n % 2 ^ Spec.N ≥ 2 ^ (Spec.N - 1) := by
  refine ⟨by decide, by decide, fun ins n => ?_⟩
  rw [bit_refines_spec, Option.some.injEq]
  exact Spec.led_run n

end VeryFPGA
