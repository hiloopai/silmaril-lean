module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.Defs
import Silmaril.Logic.Milawa.Level10.Typed.Thms
import Silmaril.Logic.Milawa.Level10.Mixed.Thms
import Silmaril.Logic.Milawa.Level10.Wrapper.Thms

public section

namespace Silmaril.Milawa.Level11.Rewrite.Conditional.Proofs

open Level1 (Appeal)
open OrderedRewrite (Batch)

private theorem row_claims {ctx : Context} {plan : PlanView} (row : PlanInput ctx plan) :
    row.children.map Appeal.claim = plan.premises.formulas := by
  have residual : goalFormulas plan.prime.toList = some (row.residual.proofs.map Appeal.claim) :=
    beq_iff_eq.mp row.residual.matchesGoals_eq
  have exactResidual :
      ∀ {p : Option Clause} {claims : List Formula},
        goalFormulas p.toList = some claims → claims = (p.bind clauseFormula).toList := by
    intro p claims ordered
    cases p with
    | none => simpa [goalFormulas] using ordered.symm
    | some clause =>
      cases claim : clauseFormula clause <;>
        simp [goalFormulas, List.mapM_cons, claim] at ordered ⊢
      exact ordered.symm
  simp [PlanInput.children, Level10.PlanPremises.formulas, PlanView.premises, exactResidual residual,
    row.forced.claims]

private theorem live_premises (plan : Level10.Live.Plan) :
    (Plan.live plan).view.premises.formulas =
      Level10.orderedPremises plan.fields.prime plan.fields.forced := by
  cases h : plan.fields.prime <;> simp [Plan.view, PlanView.premises, PlanView.prime,
    PlanView.forced, Level10.orderedPremises, Level10.PlanPremises.formulas, h,
    ClauseRewrite.clause, clauseFormula] <;> rfl

private theorem buildRecord_complete {ctx : Context} {fields : Level10.PlanFields}
    {steps : Batch} {children : List Appeal}
    (guard : Level10.Typed.recordGuard ctx fields steps children = true)
    (arity : Level8.TraceArities ctx) (facts : Level10.Live.BuildFacts ctx steps)
    (checked : Appeal.checkForest ctx children = true) :
    ∃ parent, Level10.Typed.buildRecord ctx fields steps children = some parent ∧
      Level1.level.Accepts ctx parent steps.goal := by
  obtain ⟨⟨term, box, evidence⟩, rest⟩ := steps
  cases evidence with
  | rewrite _ => exact Level10.Typed.buildRecord_of_guard guard arity facts checked
  | contradiction _ =>
    exact Level10.Typed.buildRecord_of_contradiction_head guard arity facts.1 facts.2 checked

theorem build_plan_complete {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    (guard : plan.sourceOk ctx worlds index = true) (arity : Level8.TraceArities ctx)
    (facts : plan.buildFacts ctx worlds index) (row : PlanInput ctx plan.view) :
    ∃ output, plan.build worlds index row = some output := by
  cases plan with
  | failed _ => exact ⟨row.residual, rfl⟩
  | live plan =>
    unfold Plan.sourceOk at guard
    cases hasGoal : clauseFormula plan.fields.original with
    | none => simp [hasGoal] at guard
    | some goal =>
      simp only [hasGoal, Option.any_some] at guard
      obtain ⟨steps, computed, goalEq, recordGuard⟩ := Level10.Live.record_of_guard guard
      have ordered := (row_claims row).trans (live_premises plan)
      have supplied : Level10.Typed.recordGuard ctx plan.fields steps row.children = true := by
        simpa only [Level10.Typed.recordGuard, Level10.Typed.recordClaimsGuard,
          Batch.guard_claims, ordered] using recordGuard
      have checked : Appeal.checkForest ctx row.children = true := by
        simp [PlanInput.children, checkForest_append, row.residual.checked, row.forced.checked]
      obtain ⟨parent, built, accepted⟩ := buildRecord_complete supplied arity (facts steps computed) checked
      have parentClaim := (Level1.accepts_iff.mp accepted).2
      have parentChecked := (Level1.accepts_iff.mp accepted).1
      have matched : matchesGoals [plan.fields.original] [parent] = true := by
        simp [matchesGoals, goalFormulas, List.mapM_cons, hasGoal, goalEq, parentClaim]
      have forest : Appeal.checkForest ctx [parent] = true := by
        simp [Appeal.checkForest, parentChecked]
      obtain ⟨output, next, _⟩ := GoalVector.check_complete matched forest
      exact ⟨output, by simp [Plan.build, hasGoal, Level10.Live.build, computed, goalEq, built, next] <;> rfl⟩

theorem build_first_complete {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {tail : Goals} (guard : plan.sourceOk ctx worlds index = true)
    (arity : Level8.TraceArities ctx) (facts : plan.buildFacts ctx worlds index)
    (env : plan.view.forced = [] ∨ Bridge.formulaEnvOk ctx = true)
    (input : GoalVector ctx (plan.view.prime.toList ++ (tail ++ forcedClauses plan.view.forced))) :
    ∃ output, buildFirst worlds index plan tail input = some output ∧
      output.proofs.drop 1 = (input.proofs.drop plan.view.prime.toList.length).take tail.length := by
  obtain ⟨⟨row, untouched⟩, ready, tailEq⟩ := prepareGeneralCrewriteFirst_complete input env
  obtain ⟨head, compiled⟩ := build_plan_complete guard arity facts row
  exact ⟨rebuildFirst head untouched, by simp [buildFirst, ready, compiled],
    (rebuildFirst_tail head untouched).trans tailEq⟩

private theorem build_rows_complete {ctx : Context} {worlds : List World} {index : Nat}
    (arity : Level8.TraceArities ctx) :
    ∀ (plans : List Plan), plans.all (Plan.sourceOk ctx worlds index) = true →
      (∀ plan ∈ plans, plan.buildFacts ctx worlds index) →
      ∀ rows : PlanInputs ctx (plans.map Plan.view), ∃ output, buildRows worlds index plans rows = some output
  | [], _, _, .nil => ⟨⟨[], rfl, rfl⟩, rfl⟩
  | plan :: rest, guard, facts, .cons row rows => by
    have ⟨headGuard, tailGuard⟩ := Bool.and_eq_true_iff.mp guard
    obtain ⟨head, builtHead⟩ := build_plan_complete headGuard arity (facts plan List.mem_cons_self) row
    obtain ⟨tail, builtTail⟩ := build_rows_complete arity rest tailGuard
      (fun p h => facts p (List.mem_cons_of_mem _ h)) rows
    refine ⟨head.append tail, ?_⟩
    change (do
      let first ← plan.build worlds index row
      let remaining ← buildRows worlds index rest rows
      return first.append remaining) = some (head.append tail)
    simp [builtHead, builtTail]

theorem build_all_complete {ctx : Context} {worlds : List World} {index : Nat} {plans : List Plan}
    (guard : plans.all (Plan.sourceOk ctx worlds index) = true)
    (arity : Level8.TraceArities ctx) (facts : ∀ plan ∈ plans, plan.buildFacts ctx worlds index)
    (env : forcedAll (plans.map Plan.view) = [] ∨ Bridge.formulaEnvOk ctx = true)
    (input : GoalVector ctx (residuals (plans.map Plan.view) ++
      forcedClauses (forcedAll (plans.map Plan.view)))) :
    ∃ output, buildAll worlds index plans input = some output := by
  obtain ⟨parts, ready⟩ := prepareGeneralCrewriteAll_complete input env
  obtain ⟨output, rebuilt⟩ := build_rows_complete arity plans guard facts parts.rows
  exact ⟨output, by simp [buildAll, ready, rebuilt]⟩

theorem first_witness {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {old current : Goals} (guard : sourceFirst ctx worlds index plan old current = true)
    (arity : Level8.TraceArities ctx) (facts : plan.buildFacts ctx worlds index)
    (env : plan.view.forced = [] ∨ Bridge.formulaEnvOk ctx = true)
    (input : GoalVector ctx current) :
    ∃ (tail : Goals) (output : GoalVector ctx old),
      plan.view.original :: tail = old ∧
      output.proofs.drop 1 = (input.proofs.drop plan.view.prime.toList.length).take tail.length := by
  obtain ⟨accepted, goals⟩ := Bool.and_eq_true_iff.mp guard
  obtain ⟨tail, clauses, oldEq, _, clausified, currentEq⟩ := crewriteFirstProjection_iff.mp goals
  have exactClauses : forcedClauses plan.view.forced = clauses := Option.some.inj clausified
  subst clauses
  subst current
  obtain ⟨output, _, unchanged⟩ := build_first_complete accepted arity facts env input
  cases oldEq
  exact ⟨tail, output, rfl, unchanged⟩

theorem all_witness {ctx : Context} {worlds : List World} {index : Nat} {plans : List Plan}
    {old current : Goals} (guard : sourceAll ctx worlds index plans old current = true)
    (arity : Level8.TraceArities ctx) (facts : ∀ plan ∈ plans, plan.buildFacts ctx worlds index)
    (env : forcedAll (plans.map Plan.view) = [] ∨ Bridge.formulaEnvOk ctx = true)
    (input : GoalVector ctx current) :
    Nonempty (GoalVector ctx old) := by
  obtain ⟨worldAndPlans, goals⟩ := Bool.and_eq_true_iff.mp guard
  have accepted := (Bool.and_eq_true_iff.mp worldAndPlans).2
  obtain ⟨clauses, _, _, oldEq, clausified, currentEq⟩ := crewriteAllProjection_iff.mp goals
  have exactClauses : forcedClauses (forcedAll (plans.map Plan.view)) = clauses :=
    Option.some.inj clausified
  subst clauses
  subst current
  obtain ⟨output, _⟩ := build_all_complete accepted arity facts env input
  have ordered : plans.map (PlanView.original ∘ Plan.view) = old := by simpa using oldEq
  exact ⟨ordered ▸ output⟩

theorem live_row_witness {ctx : Context} {worlds : List World} {index : Nat}
    {plan : Level10.Live.Plan} (ready : Level10.Wrapper.SourceContext ctx)
    (guard : (Plan.live plan).sourceOk (Level9.Mixed.worldContext ctx worlds index) worlds index = true)
    (row : PlanInput ctx (Plan.live plan).view) :
    ∃ (parent : Appeal) (output : GoalVector ctx [plan.fields.original]) (goal : Formula),
      output.proofs = [parent] ∧ clauseFormula plan.fields.original = some goal ∧
      Level10.Live.build (Level9.Mixed.worldContext ctx worlds index)
        worlds index plan goal row.children = some parent := by
  unfold Plan.sourceOk at guard
  cases hasGoal : clauseFormula plan.fields.original with
  | none => simp [hasGoal] at guard
  | some goal =>
    simp only [hasGoal, Option.any_some] at guard
    have ordered := (row_claims row).trans (live_premises plan)
    have checked : Appeal.checkForest ctx row.children = true := by
      simp [PlanInput.children, checkForest_append, row.residual.checked, row.forced.checked]
    have lower : Level10.Mixed.crewriteGuard worlds ctx goal (row.children.map Appeal.claim)
        ⟨index, plan⟩ = true := by rw [ordered]; exact guard
    obtain ⟨parent, built, accepted⟩ := Level10.Live.build_from_checked ready lower checked
    obtain ⟨proofOk, claimEq⟩ := Level1.accepts_iff.mp accepted
    let output : GoalVector ctx [plan.fields.original] := ⟨[parent], by
      simp [matchesGoals, goalFormulas, List.mapM_cons, hasGoal, claimEq],
      by simp [Appeal.checkForest, proofOk]⟩
    exact ⟨parent, output, goal, rfl, rfl, built⟩

private theorem mixed_row_witness {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    (ready : Level10.Wrapper.SourceContext ctx)
    (guard : plan.sourceOk (Level9.Mixed.worldContext ctx worlds index) worlds index = true)
    (row : PlanInput ctx plan.view) : Nonempty (GoalVector ctx [plan.view.original]) := by
  cases plan with
  | failed _ => exact ⟨row.residual⟩
  | live _ =>
    obtain ⟨_, output, _, _⟩ := live_row_witness ready guard row
    exact ⟨output⟩

private theorem mixed_rows_witness {ctx : Context} {worlds : List World} {index : Nat}
    (ready : Level10.Wrapper.SourceContext ctx) :
    ∀ (plans : List Plan),
      plans.all (Plan.sourceOk (Level9.Mixed.worldContext ctx worlds index) worlds index) = true →
      PlanInputs ctx (plans.map Plan.view) →
      Nonempty (GoalVector ctx (plans.map (PlanView.original ∘ Plan.view)))
  | [], _, .nil => ⟨⟨[], rfl, rfl⟩⟩
  | plan :: rest, guard, .cons row rows => by
    have ⟨firstOk, restOk⟩ := Bool.and_eq_true_iff.mp guard
    obtain ⟨head⟩ := mixed_row_witness ready firstOk row
    obtain ⟨tail⟩ := mixed_rows_witness ready rest restOk rows
    exact ⟨head.append tail⟩

private theorem mixed_bridge {ctx : Context} {forces : List Formula}
    (bridge : mixedBridgeOk ctx forces = true) :
    Level10.Wrapper.SourceContext ctx ∧ (forces = [] ∨ Bridge.formulaEnvOk ctx = true) := by
  have ⟨tables, formula⟩ := Bool.and_eq_true_iff.mp bridge
  exact ⟨(Level10.Wrapper.checkContext_iff ctx).mp tables, by simpa using formula⟩

theorem mixed_first_witness {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {old current : Goals} (guard : mixedFirstOk ctx worlds index plan old current = true)
    (bridge : mixedBridgeOk ctx plan.view.forced = true)
    (input : GoalVector ctx current) :
    ∃ (tail : Goals) (output : GoalVector ctx old),
      plan.view.original :: tail = old ∧
      output.proofs.drop 1 = (input.proofs.drop plan.view.prime.toList.length).take tail.length := by
  obtain ⟨ready, env⟩ := mixed_bridge bridge
  obtain ⟨accepted, goals⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).2
  obtain ⟨tail, clauses, oldEq, _, clausified, currentEq⟩ := crewriteFirstProjection_iff.mp goals
  have exactClauses : forcedClauses plan.view.forced = clauses := Option.some.inj clausified
  subst clauses
  subst current
  obtain ⟨⟨row, untouched⟩, _, tailEq⟩ := prepareGeneralCrewriteFirst_complete input env
  obtain ⟨head⟩ := mixed_row_witness ready accepted row
  cases oldEq
  exact ⟨tail, rebuildFirst head untouched, rfl, (rebuildFirst_tail head untouched).trans tailEq⟩

theorem mixed_all_witness {ctx : Context} {worlds : List World} {index : Nat} {plans : List Plan}
    {old current : Goals} (guard : mixedAllOk ctx worlds index plans old current = true)
    (bridge : mixedBridgeOk ctx (forcedAll (plans.map Plan.view)) = true)
    (input : GoalVector ctx current) : Nonempty (GoalVector ctx old) := by
  obtain ⟨ready, env⟩ := mixed_bridge bridge
  obtain ⟨worldAndPlans, goals⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).2
  have accepted := (Bool.and_eq_true_iff.mp worldAndPlans).2
  obtain ⟨clauses, _, _, oldEq, clausified, currentEq⟩ := crewriteAllProjection_iff.mp goals
  have exactClauses : forcedClauses (forcedAll (plans.map Plan.view)) = clauses :=
    Option.some.inj clausified
  subst clauses
  subst current
  obtain ⟨parts, _⟩ := prepareGeneralCrewriteAll_complete input env
  obtain ⟨output⟩ := mixed_rows_witness ready plans accepted parts.rows
  have ordered : plans.map (PlanView.original ∘ Plan.view) = old := by simpa using oldEq
  exact ⟨ordered ▸ output⟩

end Silmaril.Milawa.Level11.Rewrite.Conditional.Proofs
