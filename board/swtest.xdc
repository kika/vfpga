# Pin data: board/FACTS.md. Hardware test for the SW3 pin question.

# 100 MHz oscillator
set_property PACKAGE_PIN G11 [get_ports clk]
set_property IOSTANDARD LVCMOS33 [get_ports clk]
create_clock -period 10.000 [get_ports clk]

# Inputs: slide switches through 10 kOhm, button with 10 kOhm pull-down
set_property PACKAGE_PIN B13 [get_ports sw2]
set_property IOSTANDARD LVCMOS33 [get_ports sw2]
set_property PACKAGE_PIN B14 [get_ports sw3]
set_property IOSTANDARD LVCMOS33 [get_ports sw3]
set_property PACKAGE_PIN P5 [get_ports btn3]
set_property IOSTANDARD LVCMOS33 [get_ports btn3]

# User LEDs, active high
set_property PACKAGE_PIN E11 [get_ports led0]
set_property IOSTANDARD LVCMOS33 [get_ports led0]
set_property PACKAGE_PIN M10 [get_ports led1]
set_property IOSTANDARD LVCMOS33 [get_ports led1]
set_property PACKAGE_PIN A10 [get_ports led2]
set_property IOSTANDARD LVCMOS33 [get_ports led2]
set_property PACKAGE_PIN D12 [get_ports led3]
set_property IOSTANDARD LVCMOS33 [get_ports led3]
