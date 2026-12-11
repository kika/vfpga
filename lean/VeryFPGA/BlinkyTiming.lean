/-
Timing of the design decoded from `build/blinky.bit`, checked by the
kernel.

`load_timing_cert` copies the timing data the analysis needs from the X-Ray
database (and every entry of the slice SDF files) into `blinkyTiming`, and
proves `blinkyTiming.slacks_eq` by `Eq.refl`: the kernel runs
`TimingCheck.slacks` on the design of `blinkyCert` (the same design
`bit_blinks` is about) and gets `blinkyTiming.slacks`. The build log shows
the slacks in ns.
-/
import VeryFPGA.BlinkyBit
import VeryFPGA.TimingExcerpt

namespace VeryFPGA

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

load_timing_cert blinkyTiming for blinkyCert from "../build/blinky.bit"
  xray "spartan7" "xc7s50" "xc7s50ftgb196-1" period_ps 10000

/-- At a clock period of 10 ns (the board's 100 MHz oscillator,
`board/FACTS.md`), every flip-flop-to-flip-flop path of the design decoded
from `build/blinky.bit` meets setup and hold, **with zero clock skew** and
in the delay model of `TimingCheck` (database values; see TRUST.md for what
this does and does not cover). Hold is met both ways `TimingCheck.slacks`
checks it: earliest arrival over both corners, and in the slow corner. The
slacks are in units of 1e-34 s.

`match ... with` makes the statement say both that the analysis succeeds
(`some`) and that the slacks are positive; `decide` checks `0 < s` on the
integer literals. -/
theorem bit_timing :
    match TimingCheck.slacks blinkyCert.excerpt.lookup blinkyTiming.lookup blinkyCert.route
      blinkyCert.phys (10000 * TimingCheck.ps) with
    | some (setup, hold, holdSlow) => 0 < setup ∧ 0 < hold ∧ 0 < holdSlow
    | none => False := by
  rw [blinkyTiming.slacks_eq]
  decide

end VeryFPGA
