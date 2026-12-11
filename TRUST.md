# Trust ledger

What each theorem in this repository says, what it does not say, and what it
rests on. "Formally verified" here means exactly what this file lists.

## The theorems

Two designs, blinky and ctrlblink. For each, one theorem about each of the
three artifacts of a build, and one about the timing of the bitstream's design.

| Theorem | About | File |
|---|---|---|
| `Spec.led_run` | the specification of "blinks" (section 1) | `lean/VeryFPGA/Spec.lean` |
| `netlist_blinks` | the Yosys netlist `build/blinky.json` (section 2) | `lean/VeryFPGA/Refine.lean` |
| `phys_blinks` | the routed design `build/blinky.fasm` (section 3) | `lean/VeryFPGA/PhysRefine.lean` |
| `bit_blinks` | the bitstream `build/blinky.bit` (section 4) | `lean/VeryFPGA/BlinkyBit.lean` |
| `ctrl_netlist_leds`, `ctrl_phys_leds`, `ctrl_bit_leds` | the same three artifacts of ctrlblink (section 5) | `CtrlRefine.lean`, `CtrlPhysRefine.lean`, `CtrlBit.lean` |
| `bit_timing`, `ctrl_bit_timing` | timing of the designs decoded from the two bitstreams (section 6) | `BlinkyTiming.lean`, `CtrlTiming.lean` |

The bitstream theorems are the strongest: they cover packing, placement,
routing, FASM generation and frame assembly. Each is obtained from the routed
design's theorem by a kernel check that the bitstream decodes to the identical
machine. The netlist theorems stand on their own against the same
specification.

## What every theorem rests on

These hold for all sections below and are not repeated there.

1. **The physical world.** The clock pad G11 receives a clean 100 MHz clock,
   and the clock network delivers each edge once to every flip-flop.
   Flip-flops power up at their configured values. IOBs with no features
   (e.g. F11, shared with the RP2040) do not drive their pad. The FPGA's
   configuration logic loads the frames as AMD UG470 describes, and
   openFPGALoader delivers the file intact (this bitstream carries no CRC).
2. **Timing is met** where section 6 does not prove it: clock skew, and
   delays outside X-Ray's model.
3. **The X-Ray database** (prjxray-db `a8b09269`, `spartan7`, die `xc7s50`,
   pinned in `TOOLS.md`): `tilegrid.json`, `tileconn.json`, `tile_type_*.json`,
   `site_type_*.json`, `segbits_*.db`, `ppips_*.db`, `package_pins.csv`,
   `part.json` and the timing files. Reverse-engineered by fuzzing the vendor
   tool.
4. **Lean**: the kernel; Lean's compiler, runtime and the C compiler, both for
   `bv_decide`'s certificate check and because the readers run as compiled
   code at build time.

No theorem uses `sorry`, a hand-written `axiom` or `native_decide`. Nothing
from synthesis, placement, routing or bitstream generation is trusted: a wrong
tool output makes a proof fail.

## 1. The specification

`Spec.led_run (n) : led (run n) = true ↔ n % 2^N ≥ 2^(N-1)`, with `N = 27`:
a 27-bit counter starting at 0, LED on its top bit. Axioms
`[propext, Quot.sound]`. The same proof fails on a wrong threshold and on
inverted polarity. All blinky theorems compose with it.

## 2. The Yosys netlist

```lean
theorem VeryFPGA.netlist_blinks (ins : Nat → String → Bool) (n : Nat) :
    Impl.outAt netlist ins "led" n = some true ↔ n % 2 ^ Spec.N ≥ 2 ^ (Spec.N - 1)
```

`netlist` is `build/blinky.json` parsed into Lean data. `Impl.outAt` is the
level of the `led` port during clock cycle `n` (for any input sequence `ins`;
blinky has none). It is `none` if the netlist is malformed: an undriven or
multiply driven net, a combinational loop, logic reading the clock network, or
a flip-flop not clocked by `clk` -> IBUF -> BUFG.

**In words:** in the netlist Yosys produced, `led` is high during cycle `n`
exactly when `n mod 2^27 ≥ 2^26`.

**Does not say** anything below the netlist, about time in seconds,
electrical behaviour, or ports other than `clk` and `led`.

**Assumed, not proved:**

1. **Primitive semantics** (`Prims.lean`): `INV`, `IBUF`, `OBUF`, `BUFG`,
   `FDRE`, `CARRY4`, `LUT1`..`LUT6` (AMD UG953). Tested on every input against
   Icarus Verilog simulations of Yosys `cells_sim.v` (`make test-prims`).
   Agreement with Yosys's model is evidence, not proof, of agreement with the
   silicon.
2. **Netlist semantics** (`Impl.lean`): a synchronous machine whose state is
   the FDRE outputs; each flip-flop input traced back to flip-flop outputs and
   constants. A `LUTk` is the six-input LUT with the same table and the upper
   inputs tied to 0.
3. **The JSON parser** (`Netlist.lean`): accepts only the cell types above,
   with exactly their ports; FDRE only an `INIT` of 1 bit, `LUTk` only an
   `INIT` of `2^k` bits, most significant first (checked by `make lut-init`);
   rejects `x`/`z` bits, constant outputs, wires with an `init` attribute;
   ignores attributes and all modules but `top`. A duplicate JSON key would be
   merged silently (Yosys writes none).

**`#print axioms`:**

```
'VeryFPGA.netlist_blinks' depends on axioms: [propext, Classical.choice, Quot.sound, step_ok._native.bv_decide.ax_1_30]
```

The last one is generated by `bv_decide` in the step lemma `step_ok`. It
states that Lean's LRAT checker, run as compiled code, accepted the SAT
solver's certificate for the step formula. The other `bv_decide` axioms in
this file are of the same kind.

**Mutation test** (`make mutation`, the unchanged proof against JSON copies):

| Copy | Change | Result |
|---|---|---|
| control | none | accepted |
| cyinit | first `CARRY4`: `CYINIT` 0 -> 1 | rejected at `step_ok` (SAT counterexample) |
| swap_d | `D` inputs of two FDREs swapped | rejected at `step_ok` |
| flop_init | one FDRE `INIT` 0 -> 1 | rejected at `init_ok` |

## 3. The routed design

```lean
theorem VeryFPGA.phys_blinks :
    Phys.clockPad blinkyPhys = some "G11" ∧ Phys.pins blinkyPhys = some ([], ["E11"]) ∧
    ∀ ins n, Phys.outAt blinkyPhys ins "E11" n = some true ↔
      n % 2 ^ Spec.N ≥ 2 ^ (Spec.N - 1)
```

`blinkyPhys` is `build/blinky.fasm` read at build time: every feature checked
against the X-Ray database (`XRay.lean`), the wiring rebuilt from the enabled
PIPs and X-Ray's connectivity (`Route.lean`), features grouped by site
(`Phys.lean`). `Phys.outAt` is the level of a pad during cycle `n` under the
site models (`PhysImpl.lean`). It is `none` if any feature is outside what the
models cover, if the clock path is not pad -> ILOGIC -> BUFGCTRL -> BUFHCE ->
every flip-flop, if an output pad's tristate input is not constant 0, or if
an input is read other than once, by one flip-flop.

**In words:** in the configuration nextpnr produced, the clock enters at G11,
the only other used pad is E11, and E11 is high during cycle `n` exactly when
`n mod 2^27 ≥ 2^26`: a square wave of period 2^27 cycles, 50 % duty, starting
low. LED0 on E11 is active high (`board/FACTS.md`).

**Does not say** anything about the `.bit` (section 4), time in seconds
(100 MHz is a board fact), or electrical behaviour: the IO settings are
checked against an allow-list from `board/astria.xdc`, not modelled.

**Assumed, not proved:**

1. **Site models** (`PhysImpl.lean`, `Prims.lean`). Each feature's meaning and
   its source (prjxray fuzzer numbers refer to its `fuzzers/` notes):

   | Feature | Meaning used | Source |
   |---|---|---|
   | LUT `INIT` | `O6` = entry `A1 + 2*A2 + ... + 32*A6`; `O5` the lower 32 with A1..A5 | UG953, UG474; FASM `INIT[i]` = LUT6 `INIT[i]` is prjxray's convention |
   | LUT without `INIT` | all-zero table, output 0 without reading inputs | FASM convention; exact |
   | `?FF.ZINI`, `?5FF.ZINI` | set: power-up 0 | 011-clb-ffconfig |
   | `?FF.ZRST`, `?5FF.ZRST`, `FFSYNC` | set: synchronous reset to 0 | 011-clb-ffconfig |
   | `A5FF`..`D5FF` | second flip-flop of each LUT; shares `CE`, `SR`, `FFSYNC` | 011-clb-ffconfig, UG474 |
   | `CEUSEDMUX`, `SRUSEDMUX` | absent: CE = 1, never reset | 011, 014-clb-ffsrcemux |
   | `CLKINV` | must be absent (rising edge) | 011-clb-ffconfig |
   | `PRECYINIT.*` | carry-in from `CIN`, `AX` or 1; none set: 0 | 017-clb-precyinit |
   | `CARRY4.?CY0` | set: `DI` = `O5`, else the bypass pin | 013-clb-ncy0 |
   | CARRY4 | `Prims.carry4`; `S` = LUT `O6`; output of stage `k` from stages `0..k` only | UG953, matches Yosys on all 1024 inputs; stage cut proved exact (`carry4_stage`) |
   | `?FFMUX.XOR`, `.O6`, `.?X` | flip-flop `D` from carry sum, `O6`, bypass pin | 015-clb-nffmux (names), UG474 |
   | `?5FFMUX.IN_A`, `IN_B` | 5FF `D` from `O5`, bypass pin | 012-clb-n5ffmux |
   | `?OUTMUX.O6`, `O5`, `XOR`, `?5Q` | `?MUX` output carries `O6`, `O5`, carry sum, 5FF | 016-clb-noutmux (names), UG474 |
   | slice outputs `A`..`D`, `?Q` | `O6`, flip-flop output | UG474 |
   | `ZINV_X` | set: input `X` not inverted | feature names; consistent with the working board |
   | OLOGIC `OMUX.D1` + `OQUSED`, `DATA_RATE_TQ.BUF` | `OQ = D1`, `TQ = T1` | feature names |
   | output pads | level = `O`; tristate must be constant 0 | UG471 |
   | input pads | IOB with the clock pad's input settings, read through ILOGICE3 in pass-through | as the clock path |
   | inputs read once | each input is the `D` of exactly one flip-flop (`Machine.syncOk`) | design rule, see section 5 |
   | BUFHCE, BUFGCTRL, ILOGICE3, IDELAYE2 | pass-through, not modelled | design choice |
   | IO electrical settings, clock tile enables | allow-lists | design choice |
   | featureless sites driving a configured site | part of the design | needed for the bitstream |

2. **Wiring** (`Route.lean`), from these readings of X-Ray: nodes are the
   closure of the `tileconn.json` joins; a wire's driver is the enabled PIPs
   and `always` pseudo-PIPs into it, else its `default` pseudo-PIP; a
   pseudo-PIP from a site's input pin to its output pin is a path through the
   site, not routing; site pins with no tile wire are unwired. Hard errors: a
   node with two drivers, an enabled PIP on no traced path, a routing loop.
3. **Site grouping** (`Phys.lean`): FASM site prefixes from prjxray's naming
   rules (`segmaker.py`); global site names matched to tile-local sites by
   coordinate order; package pins from `package_pins.csv`.
4. **FASM parser** (`Fasm.lean`, `XRay.lean`): only `TILE.FEATURE` and
   `TILE.FEATURE[hi:lo] = W'b...` lines; every feature must be in the
   database; duplicates and unknown features rejected.

Not trusted, because the kernel re-checks it: the build-time computation of
the machine (`physCompile blinkyPhys = some physMachine` is checked by
evaluation), and the map from flip-flops to counter bits, which only steers
the proof.

**`#print axioms`:**

```
'VeryFPGA.phys_blinks' depends on axioms: [propext, Classical.choice, Quot.sound, phys_step_ok._native.bv_decide.ax_1_29]
```

**Tests:** `make fasm-check` (every feature in the database; malformed copies
rejected), `make route-check` (faulty wirings rejected), `make phys-check`
(simulation of the decoded machine; unsupported configurations refused), and
the mutation test `make phys-mutation`. Each mutated copy passes the FASM
check, the routing and the site models, so only the proof can reject it:

| Copy | Change | Result |
|---|---|---|
| control | none | accepted |
| lut_init | `CLBLL_L_X2Y44` ALUT `INIT` entry 58: 0 -> 1 | rejected at `phys_step_ok` |
| reroute | `SLICE_X0Y45` input `D3` moved from `DQ` to VCC | rejected at `phys_step_ok` |
| ff_init | `CLBLL_L_X2Y43` `BFF.ZINI` removed (power-up 1) | rejected at `phys_init_ok` |

## 4. The bitstream

```lean
theorem VeryFPGA.bit_blinks :
    Phys.clockPad blinkyBitPhys = some "G11" ∧ Phys.pins blinkyBitPhys = some ([], ["E11"]) ∧
    ∀ ins n, Phys.outAt blinkyBitPhys ins "E11" n = some true ↔
      n % 2 ^ Spec.N ≥ 2 ^ (Spec.N - 1)
```

`blinkyBitPhys` is `build/blinky.bit` decoded into X-Ray features, wired and
grouped by site, each step evaluated by the Lean kernel on a certificate made
at build time (`RouteExcerpt.lean`). The kernel then checks
`physCompile blinkyBitPhys = some physMachine`: the bitstream's machine is the
one proved correct in section 3, so that proof carries over without a second
SAT proof. The decode and the routing are checked in parts (one theorem per
tile), because the kernel frees memory between theorems.

**In words:** in the FPGA configured with `build/blinky.bit`, the clock enters
at G11, and E11 is high during cycle `n` exactly when `n mod 2^27 ≥ 2^26`.

**Does not say** anything about configuration registers beyond those the
reader checks: `COR0`, `COR1`, `CTL0`, `CTL1`, `MASK`, `TIMER`, `WBSTAR` and
the startup commands are recorded (`make bit-check`), not interpreted.

**Assumed, not proved:**

1. **The bitstream parse** (`Bitstream.lean`): packets per UG470 (only
   writes, only to the registers above; `IDCODE` = `0x362f093`; one frame
   data write from `FAR` = 0); frame addresses in the order of `part.json`
   (padding and block RAM frames must be zero); bits 12..0 of word 50 of each
   frame are ECC, not configuration. The frame order was cross-checked against
   `fasm2frames`: all 4970 non-zero frames match, apart from ECC.
2. **The copied database entries** in the certificate: each tile's bit layout,
   the `segbits_*.db` tables, the connectivity, site pins and PIP tables, and
   the global site names. Completeness is not trusted: every lookup is an
   `Option`, and a missing entry makes the kernel's run fail.
3. **The rules** of decoding (prjxray's exact-match rule), routing and site
   grouping, as in section 3.

Kernel-checked, so not trusted: that every set bit belongs to a known tile and
is explained by a feature, the decode itself, the routing and the grouping.
An unexplained bit is a hard failure, so a decoder bug can reject a bitstream
but never make a wrong one pass (one such bug, a truncating subtraction that
misplaced every bit of `LIOB33_SING` tiles, was found this way).

**`#print axioms`:**

```
'VeryFPGA.bit_blinks' depends on axioms: [propext, Classical.choice, Quot.sound, phys_step_ok._native.bv_decide.ax_1_29]
```

No axiom beyond those of `phys_blinks`.

**Tests** (`make bit-check`): 1,338 bits set, explained by 281 features, all of
them in the FASM. Copies of the `.bit`:

| Copy | Change | Result |
|---|---|---|
| control | none | same machine |
| lut_bit | `CLBLL_L_X2Y44` `ALUT.INIT[58]` flipped in the frame data | rejected: different machine |
| unknown_bit | a bit no database entry mentions | rejected by the reader |
| padding, bram | a bit in a padding or block RAM frame | rejected by the reader |
| idcode | `IDCODE` changed | rejected by the reader |

**Cost:** about 2 minutes (16 GB peak before the check was split into parts).

## 5. ctrlblink: inputs

```lean
theorem VeryFPGA.ctrl_bit_leds :
    Phys.clockPad ctrlBitPhys = some "G11" ∧
    Phys.pins ctrlBitPhys = some (["B14", "P5"], ["M10", "D12", "A10", "E11"]) ∧
    ∀ ins n i, i < 4 →
      (Phys.outAt ctrlBitPhys ins (ledPad i) n = some true ↔
        presses (swPad ins) (btnPad ins) n % 4 = i ∧
          (if delay2 (swPad ins) n then n % 2 ^ 27 ≥ 2 ^ 26 else n % 2 ^ 26 ≥ 2 ^ 25))

theorem VeryFPGA.CtrlSpec.db_follows (n : Nat) (v : Bool)
    (hstable : ∀ m, n ≤ m → m < n + dbCycles → b sw btn m = v) :
    db sw btn (n + dbCycles) = v

theorem VeryFPGA.CtrlSpec.db_change_stable (n : Nat)
    (hchange : db sw btn (n + 1) ≠ db sw btn n) :
    dbCycles ≤ n + 1 ∧ ∀ m, n + 1 - dbCycles ≤ m → m ≤ n → b sw btn m = db sw btn (n + 1)
```

`ctrlBitPhys` is `build/ctrlblink.bit`, decoded as for blinky. `ledPad i` is
E11, M10, A10, D12 for LED0..3. `ins n "B14"` (SW3) and `ins n "P5"` (BTN3)
are the levels the input flip-flops sample at the edge ending cycle `n`.
`presses` counts rising edges of the debounced button `db`; `delay2 f n` is
`f (n - 2)`; `b m` is the synchronized button; `dbCycles` = 2,000,000 (20 ms).
`ctrl_phys_leds` and `ctrl_netlist_leds` say the same about the routed design
and the netlist.

**In words:** for every sequence of switch and button levels, LED `i` is lit
exactly when the number of debounced presses so far is `i` modulo 4 and the
blink is in its on half: period 2^27 cycles (1.34 s) with SW3 at 1, 2^26
(0.67 s) with SW3 at 0. The debounced button takes a new value once the
synchronized button has held it for 20 ms (`db_follows`), and never otherwise
(`db_change_stable`).

**Does not say:**

- **Metastability is an assumption.** A pad that changes close to an edge can
  leave the first synchronizer flip-flop metastable. The theorem covers this
  only if that flip-flop settles to 0 or 1 before the next edge. Each input is
  read by exactly one flip-flop (`Machine.syncOk`, checked for the netlist and
  the routed design), so no two flip-flops can sample one change differently.
  Settling time is not analysed.
- **The switch is synchronized, not debounced:** a bouncing switch changes the
  blink speed back and forth during the bounce, and the theorem says so.

**Assumed, not proved:** everything in sections 2-4, the meaning of the inputs
above, and the metastability reading. nextpnr's placed netlist only tells the
proof which flip-flop holds which state bit; a wrong hint makes the proof fail.

**`#print axioms`:**

```
'VeryFPGA.ctrl_bit_leds' depends on axioms: [propext, Classical.choice, Quot.sound,
 ctrl_phys_out_ok._native.bv_decide.ax_1_15, ctrl_phys_out_ok._native.bv_decide.ax_1_20,
 ctrl_phys_out_ok._native.bv_decide.ax_1_25, ctrl_phys_out_ok._native.bv_decide.ax_1_30,
 ctrl_phys_step_ok._native.bv_decide.ax_1_8]
'VeryFPGA.CtrlSpec.db_follows' depends on axioms: [propext, Quot.sound]
'VeryFPGA.CtrlSpec.db_change_stable' depends on axioms: [propext, Quot.sound]
```

Five SAT certificates: the step lemma and one per LED of the output lemma.

**Mutation tests** (`make ctrl-mutation`):

| Level | Change | Result |
|---|---|---|
| netlist | `INIT` entry of the LUT driving `led0` flipped | rejected at `ctrl_out_ok` |
| netlist | `D` of the `sw` and `btn` synchronizers swapped | rejected at `ctrl_step_ok` |
| netlist | RTL with `DB_CYCLES = 1999999` | rejected at `ctrl_step_ok` |
| netlist | RTL with one synchronizer stage for `sw` | rejected at `ctrl_step_ok` |
| netlist | RTL reading `btn` in two places | refused by `syncOk` |
| routed | LED0 LUT `INIT` entry flipped | rejected at `ctrl_phys_out_ok` |
| routed | `A5FF.ZINI` removed (power-up 1) | rejected at `ctrl_phys_init_ok` |
| routed | `A5FFMUX.IN_A` -> `IN_B` | rejected at `ctrl_phys_step_ok` |
| routed | `AOUTMUX.A5Q` -> `O5` | refused by the site models |
| bitstream | the routed `lut_init` copy, built to a `.bit` | rejected: different machine |

Unchanged copies are accepted at every level.

**Cost:** about 5 minutes and 10.5 GB peak for `CtrlBit.lean`; the netlist and
routed-design proofs under 10 s each.

## 6. Timing

```lean
theorem VeryFPGA.bit_timing :
    match TimingCheck.slacks blinkyCert.excerpt.lookup blinkyTiming.lookup blinkyCert.route
      blinkyCert.phys (10000 * TimingCheck.ps) with
    | some (setup, hold, holdSlow) => 0 < setup ∧ 0 < hold ∧ 0 < holdSlow
    | none => False

theorem VeryFPGA.ctrl_bit_timing :
    match TimingCheck.slacks ctrlCert.excerpt.lookup ctrlTiming.lookup ctrlCert.route
      ctrlCert.phys (10000 * TimingCheck.ps) with
    | some (setup, hold, holdSlow) =>
      0 < setup ∧ 0 < holdSlow ∧ -(70 * TimingCheck.ps : Int) < hold ∧ hold < 0
    | none => False
```

The designs are the ones decoded from the bitstreams in sections 4 and 5.
`TimingCheck.slacks` computes, for every timed input of every used flip-flop
(`D`, and `CE`, `SR` where used), the latest and earliest arrival after a
clock edge at a 10 ns period, and returns:

- `setup`: worst of period - latest arrival - multiplexer allowance - setup
  requirement;
- `hold`: worst of earliest arrival - hold requirement, earliest arrival over
  both process corners;
- `holdSlow`: the same in the slow corner only.

Two hold numbers because X-Ray records hold requirements for the slow corner
only (prjxray `utils/makesdf.py`). `hold` compares fast-corner arrivals with
slow-corner requirements, which is valid only if the fast-corner requirement
is not larger; nothing here shows that. `holdSlow` is a proper slow-corner
check.

| | setup | hold (mixed corners) | hold (slow corner) |
|---|---|---|---|
| blinky | 7.151 ns | 0.027 ns | 0.474 ns |
| ctrlblink | 1.920 ns (an `SR` input) | -0.069 ns | 0.277 ns |

ctrlblink has four inputs with negative mixed-corner hold slack (-69, -34,
-25, -2 ps), all short flip-flop-to-flip-flop connections. nextpnr-xilinx does
no hold fixing.

**In words:** in X-Ray's delay model, with zero clock skew, blinky meets setup
and both hold checks at 100 MHz; ctrlblink meets setup and slow-corner hold,
and fails the mixed-corner hold check by less than 70 ps.

**Does not say:**

- Fast-corner hold, for either design.
- Clock skew: not modelled (X-Ray has no clock-net timing). Each design is
  clocked from one BUFHCE. Blinky's 27 ps mixed-corner hold margin is small.
- Paths from or to pads: the clock, the LED outputs, and the asynchronous
  inputs (the first synchronizer flip-flop is left out; the second is checked).
- Clock pulse width, maximum clock-buffer frequency, recovery and removal (no
  flip-flop uses an asynchronous set or reset).

**Assumed, not proved:**

1. **The X-Ray timing data**: delays, resistances and capacitances in
   `tile_type_*.json`, and the four `timings/CLBL*.sdf` files, themselves
   measured from the vendor tool.
2. **The synchronous `SR` requirement**, which the SDF lacks, taken from AMD
   DS189 v1.11, Table 27, `TSRCK`/`TCKSR`, -1: 0.53 ns setup, 0.05 ns hold.
   The column was read from the HTML layout, and the data sheet does not say
   whether the row covers synchronous reset. ctrlblink passes for any SR setup
   requirement up to 2.4 ns.
3. **The copied entries** in the certificate (`TimingExcerpt.lean`), converted
   exactly from decimal. Completeness is checked as in section 4.
4. **Readings of the data**: resistance x capacitance / 1e6 = ns; delay arrays
   ordered fast min, fast max, slow min, slow max; requirements take the
   largest value; a wire or PIP without timing has none; all SDF variants of a
   cell type are combined; a CARRY4 input with no SDF entry to an output has no
   path to it (checked against the CARRY4 logic); the carry link between
   slices has 0 delay, as in the database.
5. **The delay model**, chosen to be pessimistic: latest interconnect delay is
   intrinsic maxima plus path resistance x whole-net capacitance (bounds the
   Elmore delay); earliest is intrinsic minima only; LUT and flip-flop values
   are the extremes over all LUTs and flip-flops of a slice. The slice
   multiplexers have no SDF entry: hold uses 0, setup uses 0.296 ns each, the
   largest entry of the other slice multiplexers.
6. **The analysis follows the design's logic**: `TimingCheck.arr` visits the
   same signals as the site models. That correspondence is by construction and
   inspection, not proved.

**`#print axioms`:** both theorems depend on `[propext]` only. No `bv_decide`,
no compiled code.

**Tests** (`test/timing_mutation.sh`, the theorem statements on changed
inputs; `make timing-check` prints every path):

| Case | Change | Result |
|---|---|---|
| blinky | period 2.9 ns | proved (setup slack 0.051 ns) |
| blinky | period 2.8 ns | rejected: setup |
| blinky | every hold requirement + 30 ps | rejected: hold |
| ctrlblink | period 8.1 ns | proved (setup slack 0.020 ns) |
| ctrlblink | period 8.0 ns | rejected: setup |
| ctrlblink | every hold requirement + 280 ps | rejected: slow-corner hold |
| both | PIP timing removed from the certificate | rejected: analysis fails |

**Cost:** under 30 s each.
