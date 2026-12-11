/-
Timing of ctrlblink: the design decoded from `build/ctrlblink.bit`, checked by the
kernel as for blinky (`BlinkyTiming.lean`).

Compared with blinky, the analysis also covers the second flip-flop per
LUT, the flip-flop bypass inputs, the slice output selectors, `CE`, and the
synchronous `SR` (requirement from the data sheet, `TimingCheck.srSetupDS189`).
Inputs from the switch and button pads are asynchronous and not timed.
-/
import VeryFPGA.CtrlBit
import VeryFPGA.TimingExcerpt

namespace VeryFPGA

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

load_timing_cert ctrlTiming for ctrlCert from "../build/ctrlblink.bit"
  xray "spartan7" "xc7s50" "xc7s50ftgb196-1" period_ps 10000

/-- At a clock period of 10 ns, with zero clock skew and in the delay model
of `TimingCheck`, every timed input (`D`, `CE`, `SR`) of every flip-flop of
the design decoded from `build/ctrlblink.bit` meets setup, and meets hold
in the slow corner. Hold checked with mixed corners (earliest arrival over both
corners against the slow-corner requirement, the only one prjxray gives)
fails: that slack is between -70 ps and 0. Slacks are in units of 1e-34 s;
`TimingCheck.ps` is 1 ps in those units. -/
theorem ctrl_bit_timing :
    match TimingCheck.slacks ctrlCert.excerpt.lookup ctrlTiming.lookup ctrlCert.route
      ctrlCert.phys (10000 * TimingCheck.ps) with
    | some (setup, hold, holdSlow) =>
      0 < setup ∧ 0 < holdSlow ∧ -(70 * TimingCheck.ps : Int) < hold ∧ hold < 0
    | none => False := by
  rw [ctrlTiming.slacks_eq]
  decide

end VeryFPGA
