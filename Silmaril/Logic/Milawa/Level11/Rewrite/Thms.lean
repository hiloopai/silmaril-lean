module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.Rewrite

public section

namespace Silmaril.Milawa.Level11.Rewrite

open Level1 (Appeal)

theorem crewriteFirstProjection_iff {bridge : ForcedBridge} {plan : PlanView}
    {old current : Goals} :
    crewriteFirstProjectionOk bridge plan old current = true ↔
      ∃ tail forced, plan.original :: tail = old ∧ plan.progress = true ∧
        bridge.clauses plan.forced = some forced ∧
        plan.prime.toList ++ (tail ++ forced) = current := by
  cases old with
  | nil => simp [crewriteFirstProjectionOk]
  | cons head tail =>
    cases shape : bridge.clauses plan.forced <;>
      simp [crewriteFirstProjectionOk, crewriteFirstGoals, shape, and_assoc, and_left_comm]

theorem crewriteAllProjection_iff {bridge : ForcedBridge} {plans : List PlanView}
    {old current : Goals} :
    crewriteAllProjectionOk bridge plans old current = true ↔
      ∃ forced, old ≠ [] ∧ plans.any PlanView.progress = true ∧
        plans.map PlanView.original = old ∧ bridge.clauses (forcedAll plans) = some forced ∧
        residuals plans ++ forced = current := by
  cases shape : bridge.clauses (forcedAll plans) <;>
    simp [crewriteAllProjectionOk, crewriteAllGoals, shape, and_assoc]

theorem partitionFirst_proofs {ctx : Context} {prime : Option Clause} {tail forced : Goals}
    (input : GoalVector ctx (prime.toList ++ (tail ++ forced))) :
    (partitionFirst prime tail forced input).residual.proofs = input.proofs.take prime.toList.length ∧
    (partitionFirst prime tail forced input).untouched.proofs =
      (input.proofs.drop prime.toList.length).take tail.length ∧
    (partitionFirst prime tail forced input).forcedClauses.proofs =
      input.proofs.drop (prime.toList.length + tail.length) :=
  Proofs.partitionFirst_proofs input

theorem prepareCrewriteFirst_untouched {ctx : Context} {bridge : ForcedBridge} {plan : PlanView}
    {tail forced : Goals} {input : GoalVector ctx (plan.prime.toList ++ (tail ++ forced))}
    {pieces : PlanInput ctx plan × GoalVector ctx tail}
    (ready : prepareCrewriteFirst bridge plan tail forced input = some pieces) :
    pieces.2.proofs = (input.proofs.drop plan.prime.toList.length).take tail.length :=
  Proofs.prepareCrewriteFirst_untouched ready

theorem rebuildFirst_tail {ctx : Context} {original : Clause} {tail : Goals}
    (head : GoalVector ctx [original]) (untouched : GoalVector ctx tail) :
    (rebuildFirst head untouched).proofs.drop 1 = untouched.proofs := by
  change (head.proofs ++ untouched.proofs).drop 1 = untouched.proofs
  rw [← show head.proofs.length = 1 from head.proofs_length, List.drop_left]

theorem planInput_bind_complete {ctx : Context} {plan : PlanView} (input : PlanInput ctx plan) :
    ∃ assigned, input.bind = some assigned ∧
      assigned.residual.map Appeal.claim = plan.premises.residual ∧
      assigned.forced = input.forced.proofs ∧
      input.children = assigned.residual.toList ++ assigned.forced ∧
      Appeal.checkForest ctx input.children = true :=
  Proofs.planInput_bind_complete input

theorem routePlans_complete {ctx : Context} {global : List Formula} (pool : FormulaVector ctx global)
    (plans : List PlanView) (input : GoalVector ctx (residuals plans))
    (available : plans.flatMap PlanView.forced ⊆ global) :
    ∃ pieces, routePlans pool plans input = some pieces :=
  Proofs.routePlans_complete pool plans input available

/-- Once its forced clauses have been lowered, CREWRITE-ALL can fill every
plan in order, including failed plans and plans with zero residuals. -/
theorem prepareCrewriteAll_complete {bridge : ForcedBridge} {ctx : Context} {plans : List PlanView}
    {forced : Goals} (input : GoalVector ctx (residuals plans ++ forced))
    {pool : FormulaVector ctx (forcedAll plans)}
    (lowered : bridge.lowerVector (forcedAll plans) (input.split (residuals plans) forced).2 =
      some pool) :
    ∃ pieces, prepareCrewriteAll bridge plans forced input = some pieces := by
  simpa [prepareCrewriteAll, lowered] using routePlans_complete pool plans
    (input.split (residuals plans) forced).1 (fun _ => Level10.keepLast_mem.mpr)

theorem partitionUrewriteAll_ordered {ctx : Context} {old current : Goals}
    (lengths : old.length = current.length) (input : GoalVector ctx current) :
    (partitionUrewriteAll old current lengths input).residualProofs = input.proofs :=
  Proofs.partitionUrewriteAll_ordered lengths input

end Silmaril.Milawa.Level11.Rewrite
