module

import Silmaril.SSA.GimpleRTL.Thms
meta import Silmaril.SSA.GimpleRTL.Defs
import Lean

/-! Count doublings until a word wraps to zero. Each assignment aliases
one source with its destination. Block zero has a back edge. -/

namespace Silmaril.SSA.GimpleRTL.Checks
open Selection

private def double : Assign := .mult 0 (.reg 0) (.imm ⟨2⟩)

private def graph : CFG (List Assign) :=
  [⟨[double, .plus 1 (.reg 1) (.imm ⟨1⟩)], .branchZero 0 1 0⟩, ⟨[], .ret 1⟩]

private def input : Regs := write (fun _ => 0) 0 0x40000000

private def run (fuel : Nat) : Option Word :=
  (CFG.driver execute (CFG.lower expand graph)).run fuel (0, input)

example : double.expand = ⟨0, .ashift1SI (.reg 0)⟩ := rfl
example : (Assign.mult 2 (.reg 1) (.reg 0)).expand = ⟨2, .multSI (.reg 1) (.reg 0)⟩ := rfl
example : run 2 = none := by decide +kernel
example : run 3 = some 2 := by decide +kernel

private def roundTrip : Except String (Option Word) := do
  let g ← source.decode (← Lean.Json.parse (source.encode graph).compress)
  let lowered ← selected.decode (selected.encode (CFG.lower expand g))
  return (CFG.driver execute lowered).run 3 (0, input)

#guard roundTrip.toOption == some (some 2)
#guard (source.decode (source.encode [])).toOption.isNone
#guard (source.decode ((source.encode graph).setObjVal! "signed" true)).toOption.isNone
#guard (Lean.fromJson? (α := Literal) (Lean.toJson (2^32 : Nat))).toOption.isNone

private def record := r#"{
  "format": "silmaril.gimple.u32.v1",
  "blocks": [{
    "body": [
      {"mult": {"dst": 1, "x": {"reg": {"id": 0}}, "y": {"imm": {"value": 2}}}}
    ],
    "exit": {"ret": {"reg": 1}}
  }]
}"#

private def fromRecord : Except String (Option Word) := do
  let g ← source.decode (← Lean.Json.parse record)
  return (CFG.driver execute (CFG.lower expand g)).run 1 (0, fun _ => 21)

#guard fromRecord.toOption == some (some 42)

run_elab do
  for decl in #[``Assign.step_expand, ``Assign.reads_expand, ``Assign.dst_expand, ``SetSI.frame,
      ``execute_expand, ``valid_expand, ``driver_expand, ``run_expand] do
    for ax in (← Lean.collectAxioms decl) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {decl}: {ax}"

end Silmaril.SSA.GimpleRTL.Checks
