#!/usr/bin/env bash
# The netlist parser reads a LUT's INIT string from the Yosys JSON most
# significant entry first (Netlist.lean, `lutInit`). Check that on a LUT2
# instantiated with INIT = 4'b0010, which by UG953 is 1 only for I1 = 0,
# I0 = 1 (entry 1): the parsed table must be [0, 1, 0, 0], entry 0 first.
# Run from the repository root with .envrc loaded.
set -eu
OUT=build/lut_init
mkdir -p "$OUT"
cat > "$OUT/lut2.v" <<'V'
module lut2top (input wire clk, input wire a, input wire b, output wire y);
    LUT2 #(.INIT(4'b0010)) u (.I0(a), .I1(b), .O(y));
endmodule
V
yosys -q -p "synth_xilinx -flatten -arch xc7 -nosrl -nobram -nolutram -nodsp -nowidelut -top lut2top; write_json $OUT/lut2.json" "$OUT/lut2.v"
cat > "$OUT/LutInit.lean" <<L
import VeryFPGA.Netlist
open VeryFPGA
load_netlist lut2 from "../$OUT/lut2.json"
-- \`decide\` evaluates the parsed netlist and the comparison.
example : lut2.cells.any (fun
    | .lut init _ _ => init == [false, true, false, false]
    | _ => false) = true := by decide
L
(cd lean && lake env lean "../$OUT/LutInit.lean")
echo "LUT2 INIT 4'b0010 parsed as [0, 1, 0, 0] (entry 0 first): OK"
