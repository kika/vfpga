/- Per-flip-flop timing of build/blinky.bit and build/ctrlblink.bit, printed
by `make timing-check`. The same analysis as the kernel-checked
`bit_timing` and `ctrl_bit_timing`, here as compiled code with the details
shown. -/
import VeryFPGA.TimingExcerpt

open VeryFPGA TimingCheck

unsafe def report (bit : String) : IO Unit := do
  let root := (← IO.getEnv "PRJXRAY_DB_DIR").get! ++ "/spartan7"
  let c ← RouteExcerpt.build root "xc7s50" "xc7s50ftgb196-1" bit
  let L := c.excerpt.lookup
  let some dec := BitCheck.decodeAll c.bits | throw (IO.userError "decode failed")
  let some rt := RouteCheck.routeIds L dec.2.2 dec.2.1 | throw (IO.userError "routing failed")
  let some ph := PhysCheck.build L rt dec.2.1 | throw (IO.userError "grouping failed")
  let period := 10000 * ps
  let t ← TimingExcerpt.build root L rt ph period
  let te := t.lookup
  let some cd := cellD te | throw (IO.userError "cell delays missing")
  let some pd := pinDelays L te rt ph | throw (IO.userError "connection delays missing")
  let r (a : Dl) := s!"{showNs a.hi} / {showNs a.lo} / {showNs a.loSlow}"
  IO.println s!"=== {bit}"
  IO.println "All times in ns, as latest / earliest / earliest in the slow corner."
  IO.println s!"Flip-flop clock to Q: {r cd.clkQ}; setup / hold of D {showNs cd.setup} / \
    {showNs cd.hold}, of CE {showNs cd.ceSetup} / {showNs cd.ceHold}, of SR {showNs cd.srSetup} / \
    {showNs cd.srHold}; slice multiplexer allowance (setup only) {showNs cd.mux}"
  IO.println s!"LUT6 A1..A6 -> O6: {cd.lut6.map r}"
  IO.println "Routed connections from slice outputs, at the input pin:"
  for ((i, pin), dl) in pd do
    let s := ph.sites[i]!
    IO.println s!"  {s.name}.{pin}  <- {match s.input pin with
      | .pin j p => s!"{ph.sites[j]!.name}.{p}" | _ => "?"}: {r dl}"
  IO.println "Flip-flop inputs: arrival, setup slack, hold slack, slow-corner hold slack:"
  for (i, n) in Phys.flops ph do
    let s := ph.sites[i]!
    match endpoints ph cd pd (8 * ph.sites.length + 16) (i, n) with
    | some [] => IO.println s!"  {s.name} {Phys.ffName n}: no timed input"
    | some eps =>
      for (pin, a, req) in eps do
        let (su, ho, hs) := slack cd period a req
        IO.println s!"  {s.name} {Phys.ffName n} {pin}: {r a}, setup {showNs su}, hold {showNs ho}, \
          slow hold {showNs hs}"
    | none => IO.println s!"  {s.name} {Phys.ffName n}: analysis failed"
  let some (su, ho, hs) := slacks L te rt ph period | throw (IO.userError "slacks failed")
  IO.println s!"Worst setup slack {showNs su}, worst hold slack {showNs ho}, worst slow-corner \
    hold slack {showNs hs} (period 10 ns, zero skew)."

#eval report "../build/blinky.bit"
#eval report "../build/ctrlblink.bit"
