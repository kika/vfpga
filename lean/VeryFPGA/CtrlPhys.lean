/-
The routed ctrlblink design as a machine: the FASM parsed and checked
against the X-Ray database (`load_fasm`), its physical wiring computed
(`route_fasm`), its sites grouped (`load_phys`), all at build time as for
blinky (`BlinkyFasm.lean`, `BlinkyRoute.lean`, `BlinkyPhys.lean`), then
interpreted by `physCompile` (`PhysImpl.lean`). `ctrlPhysMachine` is
computed at build time and the kernel checks that it is what `physCompile`
gives.
-/
import VeryFPGA.PhysImpl
import VeryFPGA.Route
import VeryFPGA.DefByEval

namespace VeryFPGA

-- The literals are long lists (1585 FASM lines); a literal list is a term
-- nested as deep as the list is long.
set_option maxRecDepth 100000

load_fasm ctrlFasm from "../build/ctrlblink.fasm" xray "spartan7" "xc7s50"

route_fasm ctrlRouting from ctrlFasm xray "spartan7" "xc7s50"

load_phys ctrlPhys from ctrlFasm ctrlRouting xray "spartan7" "xc7s50" "xc7s50ftgb196-1"


-- The design's machine, computed while this file is compiled.
def_by_eval ctrlPhysMachine : Machine := (Phys.physCompile ctrlPhys).getD default

/-- The routed design is accepted by the model (every feature known, clock
structure as required, output pads driving, each input read once by a
flip-flop) and its machine is `ctrlPhysMachine`. Checked by the kernel. -/
theorem physCompile_ctrl : Phys.physCompile ctrlPhys = some ctrlPhysMachine := by rfl

/-- The clock enters at package pin G11; the other inputs are B14 (SW3) and
P5 (BTN3), the outputs E11, M10, A10, D12 (LED0..3; the list is in site
order). -/
theorem ctrl_pads :
    Phys.clockPad ctrlPhys = some "G11" ∧
      Phys.pins ctrlPhys = some (["B14", "P5"], ["M10", "D12", "A10", "E11"]) := by
  decide

end VeryFPGA
