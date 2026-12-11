/- Printed into build/PROOF.txt by `make proof`. -/
import VeryFPGA

open VeryFPGA

-- blinky: the Yosys netlist
#check @netlist_blinks
#print axioms netlist_blinks
-- blinky: the routed design, decoded from the FASM
#check @phys_blinks
#print axioms phys_blinks
-- blinky: the bitstream
#check @bit_blinks
#print axioms bit_blinks
-- blinky: timing of the bitstream's design
set_option maxRecDepth 1000000 in
#check @bit_timing
#print axioms bit_timing
-- ctrlblink: the specification's own theorems
#check @CtrlSpec.led_run
#print axioms CtrlSpec.led_run
#check @CtrlSpec.db_follows
#print axioms CtrlSpec.db_follows
#check @CtrlSpec.db_change_stable
#print axioms CtrlSpec.db_change_stable
-- ctrlblink: the netlist, routed design and bitstream
#check @ctrl_netlist_leds
#print axioms ctrl_netlist_leds
#check @ctrl_phys_leds
#print axioms ctrl_phys_leds
#check @ctrl_bit_leds
#print axioms ctrl_bit_leds
-- ctrlblink: timing of the bitstream's design. Printing this statement
-- takes the pretty-printer about 40 s, over the default budget; lifting it
-- affects only the printing (the proof was checked when it was built).
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#check @ctrl_bit_timing
#print axioms ctrl_bit_timing
