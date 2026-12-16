module

import Silmaril.SSA.SelectionDAG.Thms
meta import Silmaril.SSA.SelectionDAG.Defs
import Lean

/-! Client of the public DAG selector. The exit branches on the doubled
word. A second chained copy saves the original word despite the overwrite. -/

namespace Silmaril.SSA.SelectionDAG.Checks
open Selection

private def double : DAG Op :=
  ⟨[.liveIn 0, .compute (.add 1 1), .copyToReg 0 2 0, .liveIn 0, .copyToReg 3 4 1], 5, some 5⟩

private def graph : CFG (DAG Op) :=
  [⟨double, .branchZero 0 1 2⟩,
   ⟨⟨[], 0, none⟩, .ret 1⟩, ⟨⟨[], 0, none⟩, .ret 0⟩]

private def run (x : Word) : Option Word :=
  (CFG.driver execute (CFG.lower DAG.select graph)).run 2 (0, fun _ => x)

example : (Op.add 1 1).select = .shl1 1 := rfl
example : (Op.add 1 2).select = .addRR 1 2 := rfl
example : double.result? 0 0 = some .chain := rfl
example : double.result? 2 0 = some .i32 := rfl
example : double.result? 5 1 = some .glue := rfl
example : double.result? 5 2 = none := rfl
example : run 7 = some 14 := by decide +kernel
example : run 0x80000000 = some 0x80000000 := by decide +kernel

-- Forward reference, chain as data, forked chain, lost root and nonadjacent glue.
example : source.check ⟨[.compute (.add 2 2), .liveIn 0], 0, none⟩ = false := rfl
example : source.check ⟨[.liveIn 0, .copyToReg 0 1 0, .compute (.add 2 2)], 2, none⟩ =
    false := rfl
example : source.check ⟨[.liveIn 0, .copyToReg 0 1 0, .copyToReg 0 1 1], 3, none⟩ = false := rfl
example : source.check { double with root := 3 } = false := rfl
example : source.check { double with nodes := double.nodes ++ [.liveIn 1] } = false := rfl

-- Executable record tests, independent of the semantic proofs.
private def roundTrip : Except String (Option Word) := do
  let g ← source.decode (← Lean.Json.parse (source.encode graph).compress)
  let lowered ← selected.decode (selected.encode (CFG.lower DAG.select g))
  return (CFG.driver execute lowered).run 2 (0, fun _ => 7)

#guard roundTrip.toOption == some (some 14)
#guard (selected.decode (source.encode graph)).toOption.isNone
#guard (source.decode (source.encode [⟨double, .jump 1⟩])).toOption.isNone
private def unreachableBadGlue := graph ++ [⟨{ double with glue := some 0 }, .ret 0⟩]
#guard (source.decode (source.encode unreachableBadGlue)).toOption.isNone

private def record := r#"{
  "format": "silmaril.dag.i32.v1",
  "blocks": [{
    "body": {
      "nodes": [
        {"liveIn": {"reg": 0}},
        {"compute": {"op": {"add": {"x": 1, "y": 1}}}},
        {"copyToReg": {"chain": 0, "value": 2, "reg": 1}}
      ],
      "root": 3, "glue": 3
    },
    "exit": {"ret": {"reg": 1}}
  }]
}"#

private def fromRecord : Except String (Option Word) := do
  let g ← source.decode (← Lean.Json.parse record)
  return (CFG.driver execute (CFG.lower DAG.select g)).run 1 (0, fun _ => 21)

#guard fromRecord.toOption == some (some 42)

run_elab do
  for decl in #[``CFG.driver_lower, ``CFG.valid_lower, ``Profile.decode_valid,
      ``Op.eval_select, ``Op.inputs_select, ``DAG.result_select, ``DAG.valid_select,
      ``DAG.execute_select, ``valid_select, ``driver_select, ``run_select] do
    for ax in (← Lean.collectAxioms decl) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {decl}: {ax}"

end Silmaril.SSA.SelectionDAG.Checks
