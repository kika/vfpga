/-
The meaning of a `Netlist` as a synchronous machine.

State: one `Bool` per `FDRE`, in the order the flops appear in the netlist.
Each clock cycle every flop loads the value its input logic computes from the
current state and the input ports. The outputs are the values on the output
ports.

How the input logic is computed: starting from a flop's `D` (and `CE`, `R`)
net, follow each net back to the one cell that drives it, until reaching a
flop output, an input port's IBUF or a constant. The result is an expression
(`Sig`) over flop outputs and inputs; evaluating it with the primitive
functions from `Prims` gives the next value.

Inputs: `ins n name` is the level of input port `name` during cycle
`n`, which the flops sample at the edge ending cycle `n`. A machine is
accepted only if each input is read exactly once, as the `D` of one flop
(a synchronizer): then a metastable sample is one flop resolving to 0 or 1,
which is some input sequence, and the theorems hold for every sequence.

`compile` returns `none`, so that no theorem about the netlist can be proved,
when any of these holds:
- a net that the logic reads is undriven or driven by more than one cell;
- the logic contains a combinational loop (tracing runs out of steps);
- the logic reads the clock network;
- an input is read other than once, as the `D` input of a flop;
- the clock structure is not: `clk` port -> one IBUF -> one BUFG -> the `C`
  pin of every flop.

Trusted: these definitions, with `Prims`, say what the netlist means.
-/
import VeryFPGA.Prims
import VeryFPGA.Netlist

namespace VeryFPGA

/-- Which of the eight `CARRY4` outputs. -/
inductive CarryPin where
  | o0 | o1 | o2 | o3 | co0 | co1 | co2 | co3
  deriving Repr, Lean.ToExpr

def CarryPin.get : CarryPin → Prims.Carry4Out → Bool
  | .o0, r => r.o0
  | .o1, r => r.o1
  | .o2, r => r.o2
  | .o3, r => r.o3
  | .co0, r => r.co0
  | .co1, r => r.co1
  | .co2, r => r.co2
  | .co3, r => r.co3

/-- A combinational signal as an expression over flop outputs. -/
inductive Sig where
  | const (b : Bool)
  /-- The current output `Q` of flop number `k`. -/
  | flop (k : Nat)
  /-- The level of input number `k`. -/
  | input (k : Nat)
  | inv (a : Sig)
  | carry4 (pin : CarryPin) (ci cyinit d0 d1 d2 d3 s0 s1 s2 s3 : Sig)
  /-- The next value of a flop, from its `R`, `CE`, `D` inputs and current `Q`. -/
  | fdre (r ce d q : Sig)
  /-- A six-input LUT (`init` has 64 entries), inputs A1..A6. Used for the
  `O6` output of a slice LUT. -/
  | lut6 (init : List Bool) (a1 a2 a3 a4 a5 a6 : Sig)
  /-- A five-input LUT (`init` has 32 entries), inputs A1..A5. Used for the
  `O5` output of a slice LUT, which reads the lower half of its INIT. -/
  | lut5 (init : List Bool) (a1 a2 a3 a4 a5 : Sig)
  deriving Repr, Inhabited, Lean.ToExpr

/-- The value of a signal with input levels `inp` in state `st`.
`List.getD st k false` is element `k` of `st`, or `false` past the end; past
the end cannot occur, because `trace` only produces `flop k` for an existing
flop `k` and `input k` for an existing input `k`. -/
def Sig.eval (inp st : List Bool) : Sig → Bool
  | .const b => b
  | .flop k => st.getD k false
  | .input k => inp.getD k false
  | .inv a => Prims.inv (a.eval inp st)
  | .carry4 pin ci cyinit d0 d1 d2 d3 s0 s1 s2 s3 =>
    pin.get (Prims.carry4 (ci.eval inp st) (cyinit.eval inp st) (d0.eval inp st)
      (d1.eval inp st) (d2.eval inp st) (d3.eval inp st) (s0.eval inp st) (s1.eval inp st)
      (s2.eval inp st) (s3.eval inp st))
  | .fdre r ce d q =>
    Prims.fdreNext (r.eval inp st) (ce.eval inp st) (d.eval inp st) (q.eval inp st)
  | .lut6 init a1 a2 a3 a4 a5 a6 =>
    Prims.lut init [a1.eval inp st, a2.eval inp st, a3.eval inp st, a4.eval inp st,
      a5.eval inp st, a6.eval inp st]
  | .lut5 init a1 a2 a3 a4 a5 =>
    Prims.lut init [a1.eval inp st, a2.eval inp st, a3.eval inp st, a4.eval inp st,
      a5.eval inp st]

/-- A signal with no flop or input leaves: its value is fixed. -/
def Sig.closed : Sig → Bool
  | .const _ => true
  | .flop _ => false
  | .input _ => false
  | .inv a => a.closed
  | .carry4 _ ci cyinit d0 d1 d2 d3 s0 s1 s2 s3 =>
    ci.closed && cyinit.closed && d0.closed && d1.closed && d2.closed && d3.closed &&
      s0.closed && s1.closed && s2.closed && s3.closed
  | .fdre r ce d q => r.closed && ce.closed && d.closed && q.closed
  | .lut6 _ a1 a2 a3 a4 a5 a6 =>
    a1.closed && a2.closed && a3.closed && a4.closed && a5.closed && a6.closed
  | .lut5 _ a1 a2 a3 a4 a5 => a1.closed && a2.closed && a3.closed && a4.closed && a5.closed

/-- How many times input `k` occurs in a signal. -/
def Sig.uses (k : Nat) : Sig → Nat
  | .const _ => 0
  | .flop _ => 0
  | .input j => if j == k then 1 else 0
  | .inv a => a.uses k
  | .carry4 _ ci cyinit d0 d1 d2 d3 s0 s1 s2 s3 =>
    ci.uses k + cyinit.uses k + d0.uses k + d1.uses k + d2.uses k + d3.uses k +
      s0.uses k + s1.uses k + s2.uses k + s3.uses k
  | .fdre r ce d q => r.uses k + ce.uses k + d.uses k + q.uses k
  | .lut6 _ a1 a2 a3 a4 a5 a6 =>
    a1.uses k + a2.uses k + a3.uses k + a4.uses k + a5.uses k + a6.uses k
  | .lut5 _ a1 a2 a3 a4 a5 => a1.uses k + a2.uses k + a3.uses k + a4.uses k + a5.uses k

/-- What drives a net: a cell output, with the cell's inputs. -/
inductive Driver where
  | flopQ (k : Nat)
  | invO (i : Bit)
  | carry (pin : CarryPin) (ci cyinit : Bit) (di s : Bits4)
  | ibufO (i : Bit)
  | obufO (i : Bit)
  | bufgO (i : Bit)
  | lutO (init : List Bool) (ins : List Bit)

/-- Every cell output with its driver. Flops are numbered from `k` in list order. -/
def outputs : List Cell → Nat → List (Bit × Driver)
  | [], _ => []
  | .fdre _ _ _ _ _ q :: cs, k => (q, .flopQ k) :: outputs cs (k + 1)
  | .carry4 ci cy di s o co :: cs, k =>
    [(o.b0, .carry .o0 ci cy di s), (o.b1, .carry .o1 ci cy di s),
     (o.b2, .carry .o2 ci cy di s), (o.b3, .carry .o3 ci cy di s),
     (co.b0, .carry .co0 ci cy di s), (co.b1, .carry .co1 ci cy di s),
     (co.b2, .carry .co2 ci cy di s), (co.b3, .carry .co3 ci cy di s)] ++ outputs cs k
  | .inv i o :: cs, k => (o, .invO i) :: outputs cs k
  | .ibuf i o :: cs, k => (o, .ibufO i) :: outputs cs k
  | .obuf i o :: cs, k => (o, .obufO i) :: outputs cs k
  | .bufg i o :: cs, k => (o, .bufgO i) :: outputs cs k
  | .lut init ins o :: cs, k => (o, .lutO init ins) :: outputs cs k

/-- All cells driving net `n` (a well-formed net has exactly one). -/
def driversOf (nl : Netlist) (n : Nat) : List Driver :=
  (outputs nl.cells 0).filterMap fun (b, d) => if b == .net n then some d else none

/-- Follow `b` back to flop outputs and constants. `fuel` bounds the number of
cells passed through; running out means a combinational loop. Inside the
`Option` `do` block, `← x` stops with `none` as soon as `x` is `none`. -/
def trace (nl : Netlist) : Nat → Bit → Option Sig
  | _, .const b => some (.const b)
  | 0, .net _ => none
  | fuel + 1, .net n =>
    match driversOf nl n with
    | [.flopQ k] => some (.flop k)
    | [.invO i] => do return .inv (← trace nl fuel i)
    | [.carry pin ci cy di s] => do
      return .carry4 pin (← trace nl fuel ci) (← trace nl fuel cy)
        (← trace nl fuel di.b0) (← trace nl fuel di.b1) (← trace nl fuel di.b2)
        (← trace nl fuel di.b3) (← trace nl fuel s.b0) (← trace nl fuel s.b1)
        (← trace nl fuel s.b2) (← trace nl fuel s.b3)
    | [.obufO i] => trace nl fuel i
    -- an input port (never `clk`, which is not in `nl.inputs`)
    | [.ibufO (.net p)] => (nl.inputs.findIdx? (·.2 == p)).map .input
    -- a `k`-input LUT is the six-input LUT with the same table and inputs
    -- `k+1`..6 tied to 0: those inputs then always pick the lower half of
    -- the remaining table (`Prims.lut`, `evens`), and on a table of one
    -- entry `evens` changes nothing, so the result is entry
    -- `I0 + 2*I1 + ... + 2^(k-1)*I(k-1)` of `init`, as for a LUTk
    | [.lutO init ins] => do
      let as ← ins.mapM (trace nl fuel)
      match as ++ List.replicate (6 - as.length) (.const false) with
      | [a1, a2, a3, a4, a5, a6] => some (.lut6 init a1 a2 a3 a4 a5 a6)
      | _ => none
    | _ => none

/-- The pins of one flop. -/
structure Flop where
  init : Bool
  c : Bit
  ce : Bit
  d : Bit
  r : Bit
  q : Bit

def flops (nl : Netlist) : List Flop :=
  nl.cells.filterMap fun
    | .fdre init c ce d r q => some { init, c, ce, d, r, q }
    | _ => none

/-- The net of the single design clock: the output of the only BUFG, whose
input is driven only by an IBUF from the `clk` port, which no cell drives. -/
def designClock (nl : Netlist) : Option Nat :=
  let bufgs : List (Bit × Bit) := nl.cells.filterMap fun
    | .bufg i o => some (i, o)
    | _ => none
  match bufgs, driversOf nl nl.clk with
  | [(.net bi, .net bo)], [] =>
    match driversOf nl bi with
    | [.ibufO (.net p)] => if p == nl.clk then some bo else none
    | _ => none
  | _, _ => none

/-- A netlist compiled to a machine: the names of its inputs (`Sig.input k`
reads `inputs[k]`), initial state, next-state expression of each flop, and
each output with its expression. -/
structure Machine where
  inputs : List String
  init : List Bool
  next : List Sig
  outs : List (String × Sig)
  deriving Repr, Inhabited, Lean.ToExpr

/-- Every input is read exactly once in the whole machine, and that read is
the `D` input of a flop. -/
def Machine.syncOk (m : Machine) : Bool :=
  (List.range m.inputs.length).all fun k =>
    (m.next.map (Sig.uses k) ++ m.outs.map (·.2.uses k)).sum == 1 &&
    m.next.any fun
      | .fdre _ _ (.input j) _ => j == k
      | _ => false

def compile (nl : Netlist) : Option Machine := do
  let fuel := nl.cells.length + 1
  let clk ← designClock nl
  let fs := flops nl
  -- `guard c` fails (gives `none`) unless `c` holds.
  guard (fs.all (·.c == .net clk))
  let next ← fs.mapM fun f => do
    return .fdre (← trace nl fuel f.r) (← trace nl fuel f.ce) (← trace nl fuel f.d)
      (← trace nl fuel f.q)
  let outs ← nl.outputs.mapM fun (name, n) => do return (name, ← trace nl fuel (.net n))
  let m : Machine := { inputs := nl.inputs.map (·.1), init := fs.map (·.init), next, outs }
  guard m.syncOk
  return m

/-- One clock edge with input levels `v` (by input name). -/
def Machine.step (m : Machine) (v : String → Bool) (st : List Bool) : List Bool :=
  m.next.map (·.eval (m.inputs.map v) st)

/-- Flop values after `n` clock cycles with inputs `ins`. -/
def Machine.run (m : Machine) (ins : Nat → String → Bool) : Nat → List Bool
  | 0 => m.init
  | n + 1 => m.step (ins n) (m.run ins n)

/-- Level of output `o` during cycle `n` with inputs `ins`; `none` if there
is no such output. -/
def Machine.outAt (m : Machine) (ins : Nat → String → Bool) (o : String) (n : Nat) :
    Option Bool :=
  (m.outs.lookup o).map (·.eval (m.inputs.map (ins n)) (m.run ins n))

/-- Level of output port `o` of netlist `nl` during cycle `n` with inputs
`ins`; `none` if the netlist is not well formed in the sense of `compile` or
has no output `o`. `Option.bind` continues with the machine if there is
one. -/
def Impl.outAt (nl : Netlist) (ins : Nat → String → Bool) (o : String) (n : Nat) :
    Option Bool :=
  (compile nl).bind (·.outAt ins o n)

end VeryFPGA
