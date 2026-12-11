# Board facts: Adiuvo Astria S7-50

The theorems are about pad levels. These facts connect the pads to the board:
which pad is the clock, which drives an LED, and what a switch position means.
They are assumptions of every theorem (`TRUST.md`), so each has a source.

Sources, from the vendor repository
`https://bitbucket.org/adiuvo-engineering/leonidas_embedded_development`
(cloned into `boards/astria/`, not part of this repository):

- **[NET]** KiCad netlist `Kicad_project/spartan7_dev_board/spartan7_dev_board.xml`,
  traced pin to pin. The primary source.
- **[XDC]** `xdc/io.xdc`. **[BRD]** Vivado board files in `board_defintion/`.
  **[UG]** `user_manual/Leonidas_Userguide_1_0.pdf`.
- **[XRAY]** `prjxray-db/spartan7/xc7s50ftgb196-1/package_pins.csv`.

**The vendor files describe the XC7S6 build** of the same PCB ([UG] p.12: the
footprint takes parts up to the XC7S50). The pin locations carry over: all 100
FPGA IO pins in [NET] match [XRAY] in pin, bank and function. The board files
are also wrong about two switches (see SW3 below).

## Facts

| Fact | Value | Source |
|---|---|---|
| FPGA | XC7S50, package FTGB196; JTAG IDCODE `0x362f093`. Speed grade not marked; `-1` (slowest) assumed | chip marking; `openFPGALoader --detect` |
| Clock | 100 MHz oscillator U10 (Kyocera KC2520Z100) -> 33 Ω -> **G11** (`IO_L12P_T1_MRCC_14`), LVCMOS33. Its enable is pulled up; nothing else can stop it | [NET], [BRD] |
| LEDs | LED0..3 on **E11, M10, A10, D12**. Pin -> 110 Ω -> LED -> GND: **active high** | [NET], [XDC], [BRD] |
| SW3 | **B14**. Slide switch to +3V3 or GND through 10 kΩ: **down = 1, up = 0** | [NET]; hardware test |
| BTN3 | **P5**. Button from +3V3, 10 kΩ pull-down: **pressed = 1** | [NET], [BRD]; hardware test |
| IO voltage | Banks 14, 34 and 0 at 3.3 V; all pins LVCMOS33 | [NET] |
| JTAG | FTDI FT232H, USB ID 0403:6014; openFPGALoader needs `-c ft232`. `60-veryfpga-ft232h.rules` allows use without root | [NET]; tested |

**SW3 and the board files.** [BRD] puts SW3 on B13 and pairs the switches the
other way round. The hardware test `rtl/swtest.v` with `board/swtest.xdc`
(SW2 -> LED0, SW3 -> LED1, BTN3 -> LED2) showed that [NET] is right: the
switch labelled SW3 drives B14.

**The RP2040** shares ten bank-14 pins with the FPGA (E13, C14, F11, F13, F12,
F14, G14, D13, E12, D14, each through 33 Ω). It has no connection to the clock,
the LEDs, SW3, BTN3, JTAG or the configuration pins [NET]. The designs here
leave those ten pins unconfigured, which `TRUST.md` assumes means not driven.

## Pins used

- blinky (`board/astria.xdc`): clock G11, LED0 E11.
- ctrlblink (`board/ctrlblink.xdc`): clock G11, SW3 B14, BTN3 P5 (inputs, no
  pull), LED0..3 E11, M10, A10, D12 (12 mA, slow slew).

Both run on the board.
