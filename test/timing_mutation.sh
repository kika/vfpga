#!/usr/bin/env bash
# Timing test: the timing theorems must fail for a clock period shorter than
# the critical path, for a hold requirement above the hold slack, and for a
# certificate with missing timing data. The unchanged certificates and a
# period just above the critical path must pass. Run from the repository
# root with .envrc loaded.
set -u
OUT=build/timing_mutation
mkdir -p "$OUT"
status=0

# The statements, as a Bool so that the kernel can decide them without the
# slacks_eq equation (which exists only for the unchanged data): blinky
# (`bit_timing`) needs all three slacks positive, ctrlblink
# (`ctrl_bit_timing`) setup and slow-corner hold.
BLINKY_OK='decide (0 < setup) \&\& decide (0 < hold) \&\& decide (0 < holdSlow)'
CTRL_OK='decide (0 < setup) \&\& decide (0 < holdSlow)'

# design, name, clock period in ps, certificate change (a TimingEx
# expression over `tim`), expected outcome
run() {
  local design=$1 name=$2 period=$3 cert=$4 expect=$5
  local import certName ok
  if [ "$design" = blinky ]; then import=BlinkyBit; certName=blinkyCert; ok=$BLINKY_OK
  else import=CtrlBit; certName=ctrlCert; ok=$CTRL_OK; fi
  local lean_file="$OUT/${design}_$name.lean" log="$OUT/${design}_$name.log"
  cat > "$lean_file" <<EOF
import VeryFPGA.$import
import VeryFPGA.TimingExcerpt
namespace VeryFPGA
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
load_timing_cert tim for $certName from "../build/$design.bit" xray "spartan7" "xc7s50" "xc7s50ftgb196-1" period_ps $period
noncomputable def cert : TimingCheck.TimingEx := $cert
theorem timing_met :
    (match TimingCheck.slacks $certName.excerpt.lookup cert.lookup $certName.route
      $certName.phys ($period * TimingCheck.ps) with
    | some (setup, hold, holdSlow) => OK
    | none => false) = true := by
  decide +kernel
end VeryFPGA
EOF
  sed -i "s/=> OK$/=> $ok/" "$lean_file"
  (cd lean && lake env lean "../$lean_file") > "$log" 2>&1
  local rc=$?
  local slacks
  slacks=$(grep -m1 -oE 'worst setup slack .* ns, worst hold slack [^ ]+ ns, worst slow-corner hold slack [^ ]+ ns' "$log")
  local label="$design $name:"
  if [ "$expect" = pass ]; then
    if [ $rc -eq 0 ]; then printf '%-26s proved (%s)\n' "$label" "$slacks"
    else printf '%-26s FAILED, expected a proof: %s\n' "$label" "$(grep -m1 error "$log")"; status=1; fi
  else
    if [ $rc -ne 0 ] && grep -q 'Tactic `decide` proved that the proposition' "$log"; then
      printf '%-26s rejected: the kernel proved the timing statement false\n' "$label"
    else
      printf '%-26s NOT rejected, test FAILED\n' "$label"; status=1
    fi
  fi
}

HOLD_PLUS='{ tim with checks := tim.checks.map fun c => if c.kind == "HOLD" then { c with vals := c.vals.map (· + PS * (TimingCheck.ps : Int)) } else c }'

run blinky control       10000 'tim' pass
run blinky period_2900    2900 'tim' pass
run blinky period_2800    2800 'tim' fail
run blinky hold_plus_30  10000 "${HOLD_PLUS/PS/30}" fail
run blinky no_pip_data   10000 '{ tim with pips := RouteCheck.NTrie.ofList [] }' fail
# ctrlblink: the critical setup path ends at a synchronous SR input
# (requirement from DS189), so the two periods test that SR is timed; the
# hold change tests the slow-corner hold check (slack 0.277 ns)
run ctrlblink control         10000 'tim' pass
run ctrlblink period_8100      8100 'tim' pass
run ctrlblink period_8000      8000 'tim' fail
run ctrlblink hold_plus_280   10000 "${HOLD_PLUS/PS/280}" fail
run ctrlblink no_pip_data     10000 '{ tim with pips := RouteCheck.NTrie.ofList [] }' fail
exit $status
