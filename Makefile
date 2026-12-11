# Run with the tools from .envrc on PATH (direnv loads it; in bash without
# direnv: . ./.envrc && make)
# Flow: yosys -> nextpnr-xilinx -> fasm2frames -> xc7frames2bit
# Commands follow the openXC7 demo-projects openXC7.mk (yosys line, minus
# -abc9, which gives the same cells here) and the
# toolchain-openxc7-releases README (nextpnr -o options, fasm2frames,
# xc7frames2bit), checked against the installed tools.

PART   ?= xc7s50ftgb196-1
FAMILY ?= spartan7
# The designs the proofs are about. Any design rtl/X.v with constraints
# board/X.xdc builds with `make build/X.bit` (e.g. the hardware test
# swtest); blinky's constraints are board/astria.xdc.
DESIGNS := blinky ctrlblink
# The design `make program` loads, e.g. `make program TOP=ctrlblink`.
TOP    ?= blinky
BUILD  := build
DB     := $(PRJXRAY_DB_DIR)/$(FAMILY)
CABLE  := ft232

# Only LUTs, INV, FDRE, CARRY4, IO buffers and BUFG may appear in the netlist.
SYNTH_OPTS := -flatten -arch xc7 -nosrl -nobram -nolutram -nodsp -nowidelut

.DELETE_ON_ERROR:
.PHONY: all program check-cells proof test-prims lut-init mutation fasm-check route-check phys-check phys-mutation bit-check timing-check ctrl-mutation verify clean

all: $(DESIGNS:%=$(BUILD)/%.bit) check-cells

$(BUILD):
	mkdir -p $@

xdc_of = $(if $(filter blinky,$(1)),board/astria.xdc,board/$(1).xdc)

.SECONDEXPANSION:

$(BUILD)/%.json: rtl/%.v | $(BUILD)
	yosys -l $(BUILD)/$*.yosys.log -p "synth_xilinx $(SYNTH_OPTS) -top $*; write_json $@" $<

# Also writes the placed netlist (`--write`), which the ctrlblink proofs read only
# as a hint for which flip-flop is which (a wrong hint fails a proof). The
# FASM is the same with and without `--write` (checked 2026-11-12).
$(BUILD)/%.fasm $(BUILD)/%.placed.json: $(BUILD)/%.json $$(call xdc_of,$$*)
	nextpnr-xilinx --device $(PART) --json $< -o xdc=$(call xdc_of,$*) -o fasm=$(BUILD)/$*.fasm \
	    --write $(BUILD)/$*.placed.json --report $(BUILD)/$*.report.json \
	    -l $(BUILD)/$*.nextpnr.log

$(BUILD)/%.frames: $(BUILD)/%.fasm
	fasm2frames --part $(PART) --db-root $(DB) $< > $@

$(BUILD)/%.bit: $(BUILD)/%.frames
	xc7frames2bit --part_file $(DB)/$(PART)/part.yaml --part_name $(PART) \
	    --frm_file $< --output_file $@

# Fail if a netlist contains any cell type outside the allowed set.
check-cells: $(DESIGNS:%=$(BUILD)/%.json)
	@for d in $(DESIGNS); do python3 -I -c 'import json,sys; \
	ok={"LUT1","LUT2","LUT3","LUT4","LUT5","LUT6","INV","FDRE","CARRY4","IBUF","OBUF","BUFG"}; \
	cells=json.load(open(sys.argv[1]))["modules"][sys.argv[2]]["cells"].values(); \
	types=sorted({c["type"] for c in cells}); bad=[t for t in types if t not in ok]; \
	print(sys.argv[2], "cell types:", " ".join(types)); \
	sys.exit("disallowed cell types: " + " ".join(bad) if bad else 0)' \
	    $(BUILD)/$$d.json $$d || exit 1; done

# Run the Lean proofs against the current netlists, FASM files and
# bitstreams and record what they were run against. lake rebuilds the proofs
# whenever one of these files changes (lean/lakefile.toml declares them as
# inputs), so PROOF.txt can only be written for the files that exist when the
# proofs succeed.
PROOF_INPUTS := $(foreach d,$(DESIGNS),$(BUILD)/$(d).json $(BUILD)/$(d).fasm \
	$(BUILD)/$(d).bit $(BUILD)/$(d).placed.json)
proof: $(PROOF_INPUTS)
	cd lean && lake build
	{ echo "Proof run: $$(date -u +%Y-%m-%dT%H:%M:%SZ)"; \
	  echo; echo "SHA-256:"; sha256sum $(PROOF_INPUTS); \
	  echo; cd lean && lake env lean ../test/Audit.lean; } > $(BUILD)/PROOF.txt
	cat $(BUILD)/PROOF.txt

# Compare lean/VeryFPGA/Prims.lean with Yosys's cells_sim.v on every input.
test-prims: | $(BUILD)
	mkdir -p $(BUILD)/prims
	iverilog -g2012 -o $(BUILD)/prims/tb.vvp -s prims_tb test/prims_tb.v \
	    $(OSS_CAD_SUITE_ROOT)/share/yosys/xilinx/cells_sim.v
	vvp -n $(BUILD)/prims/tb.vvp > $(BUILD)/prims/vectors.txt
	cd lean && lake env lean ../test/PrimsTest.lean

# The proof must reject mutated copies of the netlist.
mutation: $(BUILD)/blinky.json
	cd lean && lake build
	test/mutation.sh

# Every FASM feature parsed and found in the X-Ray database.
fasm-check: $(BUILD)/blinky.fasm
	cd lean && lake build
	cd lean && lake env lean ../test/FasmReport.lean

# Physical wiring reconstructed; faulty FASM copies rejected.
route-check: $(BUILD)/blinky.fasm
	cd lean && lake build
	cd lean && lake lean ../test/RouteReport.lean
	test/route_mutation.sh

# The decoded design simulates like the specification; the site models
# refuse configurations they do not cover.
phys-check: $(BUILD)/blinky.fasm
	cd lean && lake build
	cd lean && lake lean ../test/PhysSim.lean
	test/phys_mutation.sh

# The routed-design proof must reject FASM copies with one logic change.
phys-mutation: $(BUILD)/blinky.fasm
	cd lean && lake build
	test/phys_proof_mutation.sh

# The bitstream decoded and compared with the FASM; faulty copies of the
# bitstream rejected by the reader or by the theorem.
bit-check: $(BUILD)/blinky.bit
	cd lean && lake build
	cd lean && lake lean ../test/BitReport.lean
	test/bit_mutation.sh

# Per-flip-flop timing of both bitstreams' designs; the timing
# theorems must fail for a too short clock period, a raised hold requirement
# and missing timing data.
timing-check: $(BUILD)/blinky.bit $(BUILD)/ctrlblink.bit
	cd lean && lake build
	cd lean && lake env lean ../test/TimingReport.lean
	test/timing_mutation.sh

# The netlist parser reads LUT INIT strings most significant entry first.
lut-init: | $(BUILD)
	cd lean && lake build
	test/lut_init.sh

# The ctrlblink proofs must reject faulty netlists, FASM files and a
# faulty bitstream (about 15 minutes, up to about 11 GB).
ctrl-mutation: $(PROOF_INPUTS)
	cd lean && lake build
	test/ctrl_mutation.sh

verify: all proof test-prims lut-init mutation fasm-check route-check phys-check phys-mutation \
	bit-check timing-check ctrl-mutation

# SRAM load only; does not touch the configuration flash.
program: $(BUILD)/$(TOP).bit
	openFPGALoader -c $(CABLE) $<

clean:
	rm -rf $(BUILD)
