module

public import Silmaril.Logic.Milawa.Level11.Waterfall.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.Waterfall

public section

namespace Silmaril.Milawa.Level11.Waterfall

theorem runForest_spec {control : Control} {strategy steps : Object} {depth : Nat}
    {goals : Goals} {records : Forest}
    (computed : runForest control strategy depth steps goals = some records) :
    records.roots = goals ∧ records.transitionOk control.ctx control.worlds control.selection.worldIndex = true :=
  Proofs.run_spec control strategy depth steps goals computed

theorem sourceOk_iff {ctx : Context} {worlds : List World} {method : String} {extras : Extras}
    {old current : Goals} :
    sourceOk ctx worlds method extras old current = true ↔
      method = "WATERFALL" ∧ extras.records.shapeOk = true ∧ extras.records.roots = old ∧
      extras.records.frontier = current ∧ old ≠ current ∧
      ∃ world, World.resolve ctx extras.worldIndex worlds = some world ∧
        runForest (extras.control ctx worlds world) extras.strategy extras.maxDepth extras.strategy old =
          some extras.records :=
  Proofs.source_spec

/-- The concrete guard supplies each local transition. The cumulative
tables and forced-formula bridge support the ordered recursive routing. -/
theorem backward_witness {ctx : Context} {worlds : List World} {method : String}
    {extras : Extras} {old current : Goals}
    (accepted : sourceOk ctx worlds method extras old current = true)
    (arity : extras.records.arityOk ctx = true) (ready : Level9.Wrapper.SourceContext ctx)
    (env : extras.records.forces = [] ∨ Bridge.formulaEnvOk ctx = true)
    (pool : GoalVector ctx current) :
    ∃ output : GoalVector ctx old,
      ForestRouting ctx worlds extras.worldIndex pool.proofs extras.records output.proofs :=
  Proofs.backward_witness accepted arity ready env pool

theorem StepRouting.stop_lookup {ctx : Context} {worlds : List World} {index : Nat}
    {pool : List Level1.Appeal} {tree : Waterstep} {proof : Level1.Appeal}
    (routed : StepRouting ctx worlds index pool tree proof) (tag : tree.method = "STOP") :
    ∃ claim, clauseFormula tree.clause = some claim ∧
      pool.find? (fun p => p.claim == claim) = some proof :=
  Proofs.stop_lookup routed tag

end Silmaril.Milawa.Level11.Waterfall
