# Pin data: board/FACTS.md (KiCad netlist, vendor XDC, X-Ray package pins,
# hardware test of 2026-11-11 for SW3 and BTN3).

# 100 MHz oscillator U10 -> 33 ohm -> G11 (IO_L12P_T1_MRCC_14, bank 14, 3.3 V)
set_property PACKAGE_PIN G11 [get_ports clk]
set_property IOSTANDARD LVCMOS33 [get_ports clk]
create_clock -period 10.000 [get_ports clk]

# SW3: B14 (IO_L5N_T0_D07_14, bank 14, 3.3 V) via 10 kOhm; down = 1
set_property PACKAGE_PIN B14 [get_ports sw]
set_property IOSTANDARD LVCMOS33 [get_ports sw]
# BTN3: P5 (IO_L24P_T3_34, bank 34, 3.3 V) via 10 kOhm, 10 kOhm pull-down; pressed = 1
set_property PACKAGE_PIN P5 [get_ports btn]
set_property IOSTANDARD LVCMOS33 [get_ports btn]

# LED0..LED3: pin -> 110 ohm -> LED -> GND, active high (bank 14, 3.3 V)
set_property PACKAGE_PIN E11 [get_ports led0]
set_property IOSTANDARD LVCMOS33 [get_ports led0]
set_property PACKAGE_PIN M10 [get_ports led1]
set_property IOSTANDARD LVCMOS33 [get_ports led1]
set_property PACKAGE_PIN A10 [get_ports led2]
set_property IOSTANDARD LVCMOS33 [get_ports led2]
set_property PACKAGE_PIN D12 [get_ports led3]
set_property IOSTANDARD LVCMOS33 [get_ports led3]
