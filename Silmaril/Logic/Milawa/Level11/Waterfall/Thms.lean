module

public import Silmaril.Logic.Milawa.Level11.Waterfall.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.Waterfall

public section

namespace Silmaril.Milawa.Level11.Waterfall

theorem runForest_spec {world : World} {strategy steps : Object} {depth : Nat}
    {goals : Goals} {records : Forest}
    (computed : runForest world strategy depth steps goals = some records) :
    records.roots = goals ∧ records.transitionOk = true :=
  Proofs.run_spec world strategy depth steps goals computed

theorem sourceOk_iff {ctx : Context} {worlds : List World} {method : String} {extras : Extras}
    {old current : Goals} :
    sourceOk ctx worlds method extras old current = true ↔
      method = "WATERFALL" ∧ extras.records.shapeOk = true ∧ extras.records.roots = old ∧
      extras.records.frontier = current ∧ old ≠ current ∧
      ∃ world, World.resolve ctx extras.worldIndex worlds = some world ∧
        runForest world extras.strategy extras.maxDepth extras.strategy old = some extras.records :=
  Proofs.source_spec

/-- The concrete supported WATERFALL guard supplies every local transition.
The checked Level 7 environment and recursive term arities suffice to
rebuild the old ordered forest, with exact STOP and SPLIT routing. -/
theorem backward_witness {ctx : Context} {worlds : List World} {method : String}
    {extras : Extras} {old current : Goals}
    (accepted : sourceOk ctx worlds method extras old current = true)
    (arity : extras.records.arityOk ctx = true) (ready : Level6.SourceContext ctx)
    (pool : GoalVector ctx current) :
    ∃ output : GoalVector ctx old, ForestRouting ctx pool.proofs extras.records output.proofs :=
  Proofs.backward_witness accepted arity ready pool

theorem StepRouting.stop_lookup {ctx : Context} {pool : List Level1.Appeal} {tree : Waterstep}
    {proof : Level1.Appeal} (routed : StepRouting ctx pool tree proof) (tag : tree.method = "STOP") :
    ∃ claim, clauseFormula tree.clause = some claim ∧
      pool.find? (fun p => p.claim == claim) = some proof :=
  Proofs.stop_lookup routed tag

end Silmaril.Milawa.Level11.Waterfall
