/-
`load_flop_hint`: for each flip-flop of a routed design, which bit of the
specification state it holds, read at build time from nextpnr's placed
netlist (`--write`) and the Yosys netlist.

Not trusted. The result only tells a proof which flip-flop is which (the
abstraction function); if it were wrong, the proof would fail. Chain:
placed flip-flop (site, `AFF`..`D5FF`) -> nextpnr cell whose `NEXTPNR_BEL`
is that BEL -> the Yosys cell of the same name -> its `Q` net -> the Yosys
register name and bit carrying that net -> the register's offset.
-/
import Lean
import VeryFPGA.PhysImpl

open Lean Elab Command

namespace VeryFPGA.FlopHint

def getObj (j : Json) (what : String) : Except String (List (String × Json)) :=
  match j with
  | .obj kv => pure kv.toList
  | _ => throw s!"{what}: expected an object"

/-- The top module of a JSON netlist. -/
def topModule (j : Json) : Except String Json := do
  let mods ← getObj (← j.getObjVal? "modules") "modules"
  match mods.filter fun (_, m) =>
      ((m.getObjVal? "attributes" >>= (·.getObjVal? "top")).toOption.isSome) with
  | [(_, m)] => pure m
  | l => throw s!"expected one top module, found {l.length}"

def hint (d : Phys.PhysDesign) (placed yosys : Json) (offsets : List (String × Nat)) :
    Except String (List Nat) := do
  let pcells ← getObj (← (← topModule placed).getObjVal? "cells") "placed cells"
  let bel : List (String × String) := pcells.filterMap fun (n, c) =>
    match c.getObjVal? "attributes" >>= (·.getObjValAs? String "NEXTPNR_BEL") with
    | .ok b => some (b, n)
    | .error _ => none
  let ym ← topModule yosys
  let ycells ← getObj (← ym.getObjVal? "cells") "netlist cells"
  let names ← getObj (← ym.getObjVal? "netnames") "netnames"
  (Phys.flops d).mapM fun (i, n) => do
    let some s := d.sites[i]? | throw s!"no site {i}"
    let b := s!"{s.name}/{Phys.ffName n}"
    let some cell := bel.lookup b | throw s!"no placed cell at {b}"
    let some yc := ycells.lookup cell | throw s!"cell {cell} not in the Yosys netlist"
    let q ← match yc.getObjVal? "connections" >>= (·.getObjVal? "Q") >>= (·.getArrVal? 0) >>=
        (·.getNat?) with
      | .ok q => pure q
      | .error e => throw s!"cell {cell}: {e}"
    let found := offsets.findSome? fun (reg, off) => do
      let v ← (names.lookup reg)
      let bits ← (v.getObjValAs? (Array Json) "bits").toOption
      let k ← bits.toList.findIdx? (·.getNat?.toOption == some q)
      some (off + k)
    match found with
    | some k => pure k
    | none => throw s!"cell {cell} at {b}: its Q net {q} is in none of the registers"

end VeryFPGA.FlopHint

namespace VeryFPGA

/-- `load_flop_hint x for d from "placed.json" "netlist.json" offsets o`
defines `x : List Nat`, the state bit of each flip-flop of `d` (in
`Phys.flops` order), with register offsets `o : List (String × Nat)`. -/
elab "load_flop_hint " id:ident " for " d:ident " from " placed:str yosys:str
    " offsets " offs:ident : command => do
  let design ← unsafe evalConst Phys.PhysDesign
    (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d)
  let offsets ← unsafe evalConst (List (String × Nat))
    (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo offs)
  let read (p : String) : CommandElabM Json := do
    match Json.parse (← IO.FS.readFile p) with
    | .ok j => pure j
    | .error e => throwError "{p}: {e}"
  let bits ← match FlopHint.hint design (← read placed.getString) (← read yosys.getString)
      offsets with
    | .ok b => pure b
    | .error e => throwError "load_flop_hint: {e}"
  let name := (← getCurrNamespace) ++ id.getId
  liftCoreM do
    addAndCompile <| .defnDecl {
      name, levelParams := [], type := mkApp (mkConst ``List [.zero]) (mkConst ``Nat),
      value := toExpr bits, hints := .regular 0, safety := .safe }
    enableRealizationsForConst name

end VeryFPGA
