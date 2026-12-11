#!/usr/bin/env bash
# ctrlblink mutation test: the unchanged ctrlblink proofs must fail on faulty copies
# of the design, at each level, and pass on the unchanged copy.
# - netlist (CtrlRefine.lean): Yosys JSON edits, and netlists synthesized from
#   faulty copies of rtl/ctrlblink.v;
# - routed design (CtrlPhys.lean + CtrlPhysRefine.lean): FASM edits that the
#   FASM check, the routing and the site models all accept;
# - bitstream (CtrlBit.lean): a bitstream built by fasm2frames/xc7frames2bit
#   from one of the faulty FASM copies, against `ctrlPhysMachine`.
# Run from the repository root with .envrc loaded. Takes about 15 minutes
# (the two bitstream runs take about 5 minutes each).
set -u
OUT=build/ctrl_mutation
mkdir -p "$OUT"
status=0
DB="$PRJXRAY_DB_DIR/spartan7"
PART=xc7s50ftgb196-1

# Write a Lean file: the given header lines, then the given Lean files with
# their imports hoisted to the top (Lean requires imports first).
assemble() {
  local out=$1; shift
  python3 -I - "$out" "$@" <<'PY'
import sys
out, parts = sys.argv[1], sys.argv[2:]
text = []
for p in parts:
    text += open(p).read().split("\n") if p.endswith(".lean") else p.split("\\n")
drop = {"import VeryFPGA.CtrlBlink", "import VeryFPGA.CtrlPhys"}
imports = sorted({l for l in text if l.startswith("import ") and l not in drop})
rest = [l for l in text if not l.startswith("import ")]
open(out, "w").write("\n".join(imports + rest))
PY
}

# report NAME RC LOG EXPECT(pass|fail) [pattern of errors that do not count]
report() {
  local name=$1 rc=$2 log=$3 expect=$4 early=${5:-}
  local first
  first=$(grep -m1 -E 'error' "$log" | sed -E 's/^[^:]*:([0-9]+):[0-9]+: error: /line \1: /' | cut -c1-140)
  if [ "$expect" = pass ]; then
    if [ "$rc" -eq 0 ]; then printf '  %-16s proof accepted, as required\n' "$name:"
    else printf '  %-16s proof FAILED: %s\n' "$name:" "$first"; status=1; fi
  elif [ -n "$early" ] && grep -qE "$early" "$log"; then
    printf '  %-16s rejected before the proof (%s), test FAILED\n' "$name:" "$first"; status=1
  elif [ "$rc" -ne 0 ]; then
    printf '  %-16s REJECTED, as required: %s\n' "$name:" "$first"
  else
    printf '  %-16s ACCEPTED, test FAILED\n' "$name:"; status=1
  fi
}

echo "Netlist (CtrlRefine.lean):"
python3 -I - build/ctrlblink.json "$OUT" <<'PY'
import json, sys
src, out = sys.argv[1], sys.argv[2]
def top(d):
    return [m for m in d["modules"].values() if m.get("attributes", {}).get("top", "").lstrip("0") == "1"][0]
def write(name, d):
    json.dump(d, open(f"{out}/{name}.json", "w"))
d = json.load(open(src)); write("control", d)
# lut_init: the LUT driving the led0 output buffer, INIT entry 0 flipped
d = json.load(open(src)); m = top(d)
led0 = m["ports"]["led0"]["bits"][0]
obuf = [c for c in m["cells"].values() if c["type"] == "OBUF" and c["connections"]["O"] == [led0]][0]
lut = [c for c in m["cells"].values() if c["type"].startswith("LUT") and c["connections"]["O"] == obuf["connections"]["I"]][0]
init = lut["parameters"]["INIT"]
lut["parameters"]["INIT"] = init[:-1] + ("1" if init[-1] == "0" else "0")
write("lut_init", d)
# swap_inputs: the first synchronizer flip-flops of sw and btn swap inputs
d = json.load(open(src)); m = top(d)
def flop_of(reg):
    q = m["netnames"][reg]["bits"][0]
    return [c for c in m["cells"].values() if c["type"] == "FDRE" and c["connections"]["Q"] == [q]][0]
a, b = flop_of("sw_m"), flop_of("btn_m")
a["connections"]["D"], b["connections"]["D"] = b["connections"]["D"], a["connections"]["D"]
write("swap_inputs", d)
PY
# RTL variants, synthesized with the same flags as the Makefile
sed 's/localparam integer DB_CYCLES = 2000000;/localparam integer DB_CYCLES = 1999999;/' rtl/ctrlblink.v > "$OUT/db_off_by_one.v"
sed 's/        sw_s <= sw_m;/        sw_s <= sw;/' rtl/ctrlblink.v > "$OUT/one_sync.v"
sed 's/        btn_s <= btn_m;/        btn_s <= btn_m \& btn;/' rtl/ctrlblink.v > "$OUT/input_twice.v"
for v in db_off_by_one one_sync input_twice; do
  if cmp -s rtl/ctrlblink.v "$OUT/$v.v"; then echo "  $v: RTL edit did not apply, test FAILED"; status=1; continue; fi
  yosys -q -p "synth_xilinx -flatten -arch xc7 -nosrl -nobram -nolutram -nodsp -nowidelut -top ctrlblink; write_json $OUT/$v.json" "$OUT/$v.v" > "$OUT/$v.yosys.log" 2>&1 \
    || { echo "  $v: synthesis failed, test FAILED"; status=1; }
done
for name in control lut_init swap_inputs db_off_by_one one_sync input_twice; do
  f="$OUT/net_$name.lean"
  assemble "$f" "import VeryFPGA.Netlist\nnamespace VeryFPGA\nload_netlist ctrlNetlist from \"../$OUT/$name.json\"\nend VeryFPGA" lean/VeryFPGA/CtrlRefine.lean
  (cd lean && lake env lean "../$f") > "$OUT/net_$name.log" 2>&1
  report "$name" $? "$OUT/net_$name.log" "$([ $name = control ] && echo pass || echo fail)" 'netlist rejected'
done

echo "Routed design (CtrlPhys.lean, CtrlPhysRefine.lean):"
F=build/ctrlblink.fasm
cp "$F" "$OUT/control.fasm"
python3 -I - "$F" "$OUT" <<'PY'
import sys
src, out = sys.argv[1], sys.argv[2]
lines = open(src).read().split("\n")
def write(name, f):
    new = [f(l) for l in lines]
    new = [l for l in new if l is not None]
    assert new != lines, name
    open(f"{out}/{name}.fasm", "w").write("\n".join(new))
# lut_init: LED0 is O6 of the B LUT of SLICE_X1Y43 (CLBLL_L_X2Y43 SLICEL_X1)
# with B6 = 1; flip INIT entry 32 (B1..B5 = 0)
key = "CLBLL_L_X2Y43.SLICEL_X1.BLUT.INIT[63:0] = 64'b"
def lut(l):
    if l.startswith(key):
        bits = list(l[len(key):]); assert len(bits) == 64
        bits[63 - 32] = "1" if bits[63 - 32] == "0" else "0"
        return key + "".join(bits)
    return l
write("lut_init", lut)
# ff_init: the A5FF of that slice powers up at 1
write("ff_init", lambda l: None if l == "CLBLL_L_X2Y43.SLICEL_X1.A5FF.ZINI" else l)
# ff5_mux: its D from the bypass pin AX (tied to 1) instead of O5
write("ff5_mux", lambda l: "CLBLL_L_X2Y43.SLICEL_X1.A5FFMUX.IN_B" if l == "CLBLL_L_X2Y43.SLICEL_X1.A5FFMUX.IN_A" else l)
# out_mux: the AMUX pin from O5 of the A LUT instead of the A5FF
write("out_mux", lambda l: "CLBLL_L_X2Y43.SLICEL_X1.AOUTMUX.O5" if l == "CLBLL_L_X2Y43.SLICEL_X1.AOUTMUX.A5Q" else l)
PY
for name in control lut_init ff_init ff5_mux out_mux; do
  f="$OUT/phys_$name.lean"
  sed "s|\"../build/ctrlblink.fasm\"|\"../$OUT/$name.fasm\"|" lean/VeryFPGA/CtrlPhys.lean > "$OUT/CtrlPhys_$name.lean"
  assemble "$f" "$OUT/CtrlPhys_$name.lean" lean/VeryFPGA/CtrlPhysRefine.lean
  (cd lean && lake env lean "../$f") > "$OUT/phys_$name.log" 2>&1
  report "$name" $? "$OUT/phys_$name.log" "$([ $name = control ] && echo pass || echo fail)" \
    'FASM rejected|routing rejected|load_phys:'
done

echo "Bitstream (CtrlBit.lean): built from the lut_init FASM copy"
fasm2frames --part $PART --db-root "$DB" "$OUT/lut_init.fasm" > "$OUT/lut_init.frames" \
  && xc7frames2bit --part_file "$DB/$PART/part.yaml" --part_name $PART \
       --frm_file "$OUT/lut_init.frames" --output_file "$OUT/lut_bit.bit" > /dev/null \
  || { echo "  lut_bit: bitstream generation failed, test FAILED"; status=1; }
cp build/ctrlblink.bit "$OUT/control.bit"
for name in control lut_bit; do
  f="$OUT/bit_$name.lean"
  cat > "$f" <<EOF
import VeryFPGA.RouteExcerpt
import VeryFPGA.CtrlPhys
namespace VeryFPGA
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
load_bit_cert cert from "../$OUT/$name.bit" xray "spartan7" "xc7s50" "$PART"
theorem same_machine : Phys.physCompile cert.phys = some ctrlPhysMachine := by rfl
end VeryFPGA
EOF
  (cd lean && lake env lean "../$f") > "$OUT/bit_$name.log" 2>&1
  report "$name" $? "$OUT/bit_$name.log" "$([ $name = control ] && echo pass || echo fail)" 'bitstream rejected'
done
exit $status
