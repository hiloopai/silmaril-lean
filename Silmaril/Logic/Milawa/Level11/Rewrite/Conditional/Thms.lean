module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.ConditionalRewrite

public section

namespace Silmaril.Milawa.Level11.Rewrite.Conditional

theorem Plan.build_complete {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    (guard : plan.sourceOk ctx worlds index = true) (arity : Level8.TraceArities ctx)
    (facts : plan.buildFacts ctx worlds index) (row : PlanInput ctx plan.view) :
    ∃ output, plan.build worlds index row = some output :=
  Proofs.build_plan_complete guard arity facts row

theorem buildFirst_complete {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {tail : Goals} (guard : plan.sourceOk ctx worlds index = true)
    (arity : Level8.TraceArities ctx) (facts : plan.buildFacts ctx worlds index)
    (env : plan.view.forced = [] ∨ Bridge.formulaEnvOk ctx = true)
    (input : GoalVector ctx (plan.view.prime.toList ++ (tail ++ forcedClauses plan.view.forced))) :
    ∃ output, buildFirst worlds index plan tail input = some output ∧
      output.proofs.drop 1 = (input.proofs.drop plan.view.prime.toList.length).take tail.length :=
  Proofs.build_first_complete guard arity facts env input

theorem buildAll_complete {ctx : Context} {worlds : List World} {index : Nat} {plans : List Plan}
    (guard : plans.all (Plan.sourceOk ctx worlds index) = true)
    (arity : Level8.TraceArities ctx) (facts : ∀ plan ∈ plans, plan.buildFacts ctx worlds index)
    (env : forcedAll (plans.map Plan.view) = [] ∨ Bridge.formulaEnvOk ctx = true)
    (input : GoalVector ctx (residuals (plans.map Plan.view) ++
      forcedClauses (forcedAll (plans.map Plan.view)))) :
    ∃ output, buildAll worlds index plans input = some output :=
  Proofs.build_all_complete guard arity facts env input

/-- The live source guard and concrete builder facts suffice for the checked
backward step. The middle segment survives verbatim. -/
theorem first_witness {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {old current : Goals} (guard : sourceFirst ctx worlds index plan old current = true)
    (arity : Level8.TraceArities ctx) (facts : plan.buildFacts ctx worlds index)
    (env : plan.view.forced = [] ∨ Bridge.formulaEnvOk ctx = true)
    (input : GoalVector ctx current) :
    ∃ (tail : Goals) (output : GoalVector ctx old),
      plan.view.original :: tail = old ∧
      output.proofs.drop 1 = (input.proofs.drop plan.view.prime.toList.length).take tail.length :=
  Proofs.first_witness guard arity facts env input

/-- Each checked residual row and restored forced segment reconstructs its
original clause in the selected live context and plan order. -/
theorem all_witness {ctx : Context} {worlds : List World} {index : Nat} {plans : List Plan}
    {old current : Goals} (guard : sourceAll ctx worlds index plans old current = true)
    (arity : Level8.TraceArities ctx) (facts : ∀ plan ∈ plans, plan.buildFacts ctx worlds index)
    (env : forcedAll (plans.map Plan.view) = [] ∨ Bridge.formulaEnvOk ctx = true)
    (input : GoalVector ctx current) :
    Nonempty (GoalVector ctx old) :=
  Proofs.all_witness guard arity facts env input

/-- The mixed checker recovers the live recipe from the concrete Level 10
guard and preserves the original middle appeals verbatim. -/
theorem mixedFirst_witness {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {old current : Goals} (guard : mixedFirstOk ctx worlds index plan old current = true)
    (bridge : mixedBridgeOk ctx plan.view.forced = true)
    (input : GoalVector ctx current) :
    ∃ (tail : Goals) (output : GoalVector ctx old),
      plan.view.original :: tail = old ∧
      output.proofs.drop 1 = (input.proofs.drop plan.view.prime.toList.length).take tail.length :=
  Proofs.mixed_first_witness guard bridge input

/-- Each plan receives its own ordered residual and forced formulas, and
produces a checked appeal in the original caller context. -/
theorem mixedAll_witness {ctx : Context} {worlds : List World} {index : Nat} {plans : List Plan}
    {old current : Goals} (guard : mixedAllOk ctx worlds index plans old current = true)
    (bridge : mixedBridgeOk ctx (forcedAll (plans.map Plan.view)) = true)
    (input : GoalVector ctx current) : Nonempty (GoalVector ctx old) :=
  Proofs.mixed_all_witness guard bridge input

end Silmaril.Milawa.Level11.Rewrite.Conditional
