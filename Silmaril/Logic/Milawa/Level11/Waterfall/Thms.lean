module

public import Silmaril.Logic.Milawa.Level11.Waterfall.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.Waterfall

public section

namespace Silmaril.Milawa.Level11.Waterfall

/-- An outer failure of the live Level 9 row aborts the scan. -/
theorem scan_urewrite_abort (control : Control) (lower : Object → Clause → Option Waterstep)
    (strategy rest : Object) (clause : Clause)
    (aborted : Rewrite.Unconditional.compute control.ctx control.worlds control.selection clause = none) :
    scan control lower strategy (.cons (.symbol "UREWRITE") rest) clause = none := by
  simp [scan, technique, Rewrite.Unconditional.forward, aborted]

/-- A returned unchanged Level 9 row scans the suffix at the same depth. -/
theorem scan_urewrite_unchanged (control : Control) (lower : Object → Clause → Option Waterstep)
    (strategy rest : Object) (clause : Clause) {out : Rewrite.Unconditional.ForwardResult}
    (computed : Rewrite.Unconditional.forward control.ctx control.worlds control.selection clause = some out)
    (unchanged : out.result = clause) :
    scan control lower strategy (.cons (.symbol "UREWRITE") rest) clause =
      scan control lower strategy rest clause := by
  simp [scan, technique, computed, unchanged]

/-- An outer failure of the live Level 10 sweep aborts both conditional strategies. -/
theorem scan_crewrite_abort (control : Control) (lower : Object → Clause → Option Waterstep)
    (strategy rest action : Object) (clause : Clause) {restart : Bool}
    (kind : technique action = .conditionalRewrite restart)
    (aborted : Level10.Live.compute
      (Level9.Mixed.worldContext control.ctx control.worlds control.selection.worldIndex)
      control.worlds control.selection.worldIndex
      (Rewrite.Conditional.TacticPlan.seed clause control.selection.theoryName) = none) :
    scan control lower strategy (.cons action rest) clause = none := by
  simp [scan, kind, Rewrite.Conditional.TacticPlan.make, aborted]

/-- A returned FAIL from the checked plan producer scans the suffix at the same depth. -/
theorem scan_crewrite_fail (control : Control) (lower : Object → Clause → Option Waterstep)
    (strategy rest action : Object) (clause : Clause) {restart : Bool} {failed : Clause}
    (kind : technique action = .conditionalRewrite restart)
    (unchanged : Rewrite.Conditional.TacticPlan.make control.ctx control.worlds
      control.selection.worldIndex control.selection.theoryName control.cfast clause =
        some (.failed failed)) :
    scan control lower strategy (.cons action rest) clause =
      scan control lower strategy rest clause := by
  simp [scan, kind, unchanged]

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
