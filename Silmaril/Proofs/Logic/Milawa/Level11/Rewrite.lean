module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Defs

public section

namespace Silmaril.Milawa.Level11.Rewrite.Proofs

open Level1 (Appeal)

theorem partitionFirst_proofs {ctx : Context} {prime : Option Clause} {tail forced : Goals}
    (input : GoalVector ctx (prime.toList ++ (tail ++ forced))) :
    (partitionFirst prime tail forced input).residual.proofs = input.proofs.take prime.toList.length ∧
    (partitionFirst prime tail forced input).untouched.proofs =
      (input.proofs.drop prime.toList.length).take tail.length ∧
    (partitionFirst prime tail forced input).forcedClauses.proofs =
      input.proofs.drop (prime.toList.length + tail.length) := by
  simp [partitionFirst, GoalVector.split, List.drop_drop, Nat.add_comm]

theorem prepareCrewriteFirst_untouched {ctx : Context} {bridge : ForcedBridge} {plan : PlanView}
    {tail forced : Goals} {input : GoalVector ctx (plan.prime.toList ++ (tail ++ forced))}
    {pieces : PlanInput ctx plan × GoalVector ctx tail}
    (ready : prepareCrewriteFirst bridge plan tail forced input = some pieces) :
    pieces.2.proofs = (input.proofs.drop plan.prime.toList.length).take tail.length := by
  unfold prepareCrewriteFirst at ready
  cases lowered : bridge.lowerVector plan.forced (partitionFirst plan.prime tail forced input).forcedClauses
  · simp [lowered] at ready
  · simp [lowered] at ready
    subst pieces
    exact (partitionFirst_proofs input).2.1

private theorem residual_claims {ctx : Context} {prime : Option Clause}
    (vector : GoalVector ctx prime.toList) :
    vector.proofs.map Appeal.claim = (prime.bind clauseFormula).toList := by
  have matched : goalFormulas prime.toList = some (vector.proofs.map Appeal.claim) :=
    beq_iff_eq.mp vector.matchesGoals_eq
  cases prime with
  | none =>
    have eq := Option.some.inj matched
    exact eq.symm
  | some clause =>
    cases claim : clauseFormula clause <;>
      simp [goalFormulas, List.mapM_cons, claim] at matched
    simp [claim, ← matched]

theorem planInput_bind_complete {ctx : Context} {plan : PlanView} (input : PlanInput ctx plan) :
    ∃ assigned, input.bind = some assigned ∧
      assigned.residual.map Appeal.claim = plan.premises.residual ∧
      assigned.forced = input.forced.proofs ∧
      input.children = assigned.residual.toList ++ assigned.forced ∧
      Appeal.checkForest ctx input.children = true := by
  have exactClaims : input.children.map Appeal.claim = plan.premises.formulas := by
    simp [PlanInput.children, Level10.PlanPremises.formulas, PlanView.premises,
      residual_claims input.residual, input.forced.claims]
  obtain ⟨assigned, eq⟩ := Option.isSome_iff_exists.mp
    ((Level10.PlanPremises.bind_exact plan.premises input.children).mpr exactClaims)
  obtain ⟨residual, forced, children⟩ := Level10.PlanPremises.bind_spec eq
  have lengths : input.residual.proofs.length = assigned.residual.toList.length := by
    have goalLen := congrArg List.length (residual_claims input.residual)
    rw [List.length_map] at goalLen
    have optionClaims := congrArg Option.toList residual
    cases value : assigned.residual <;>
      simpa [PlanView.premises, value] using (goalLen.trans (congrArg List.length optionClaims).symm)
  have forcedExact : assigned.forced = input.forced.proofs := by
    have equality := congrArg (List.drop input.residual.proofs.length) children
    unfold PlanInput.children at equality
    rw [List.drop_left] at equality
    rw [lengths, List.drop_left] at equality
    exact equality.symm
  refine ⟨assigned, eq, residual, forcedExact, children, ?_⟩
  simp [PlanInput.children, checkForest_append, input.residual.checked, input.forced.checked]

private theorem pick_members {goals : List Formula} {pool selected : List Appeal}
    (picked : Level10.restoreForced goals pool = some selected) :
    selected.map Appeal.claim = goals ∧ ∀ p ∈ selected, p ∈ pool := by
  induction goals generalizing selected with
  | nil =>
    cases picked
    exact ⟨rfl, by simp⟩
  | cons goal goals ih =>
    cases first : pool.find? (fun p => p.claim == goal) with
    | none => simp [Level10.restoreForced, List.mapM_cons, first] at picked
    | some found =>
      cases rest : Level10.restoreForced goals pool with
      | none =>
        unfold Level10.restoreForced at rest
        simp [Level10.restoreForced, List.mapM_cons, first, rest] at picked
      | some tail =>
        have exactClaim := List.find?_some first
        obtain ⟨claims, members⟩ := ih rest
        unfold Level10.restoreForced at rest
        simp [Level10.restoreForced, List.mapM_cons, first, rest] at picked
        subst selected
        exact ⟨by simp [beq_iff_eq.mp exactClaim, claims],
          fun p mem => (List.mem_cons.mp mem).elim
            (fun eq => eq ▸ List.mem_of_find?_eq_some first) (members p)⟩

private theorem forest_of_subset {ctx : Context} {pool selected : List Appeal}
    (checked : Appeal.checkForest ctx pool = true) (subset : selected ⊆ pool) :
    Appeal.checkForest ctx selected = true := by
  have forest : ∀ p ∈ pool, p.checkTree ctx = true := by
    clear subset selected
    induction pool with
    | nil => simp
    | cons head rest ih =>
      have checks := Bool.and_eq_true_iff.mp checked
      intro p mem
      rcases List.mem_cons.mp mem with eq | inTail
      · exact eq ▸ checks.1
      · exact ih checks.2 p inTail
  induction selected with
  | nil => rfl
  | cons head rest ih =>
    exact Bool.and_eq_true_iff.mpr ⟨forest head (subset List.mem_cons_self),
      ih (fun _ mem => subset (List.mem_cons_of_mem _ mem))⟩

private theorem pick_exists {goals : List Formula} {pool : List Appeal}
    (available : goals ⊆ pool.map Appeal.claim) :
    ∃ selected, Level10.restoreForced goals pool = some selected := by
  induction goals with
  | nil => exact ⟨[], rfl⟩
  | cons goal rest ih =>
    obtain ⟨appeal, member, claim⟩ := List.mem_map.mp (available List.mem_cons_self)
    cases first : pool.find? (fun p => p.claim == goal) with
    | none =>
      have absent := List.find?_eq_none.mp first appeal member
      simp [claim] at absent
    | some found =>
      obtain ⟨tail, picked⟩ := ih (fun _ mem => available (List.mem_cons_of_mem _ mem))
      unfold Level10.restoreForced at picked
      exact ⟨found :: tail, by simp [Level10.restoreForced, List.mapM_cons, first, picked]⟩

theorem routePlans_complete {ctx : Context} {global : List Formula} (pool : FormulaVector ctx global)
    (plans : List PlanView) (input : GoalVector ctx (residuals plans))
    (available : plans.flatMap PlanView.forced ⊆ global) :
    ∃ pieces, routePlans pool plans input = some pieces := by
  induction plans with
  | nil => exact ⟨.nil, rfl⟩
  | cons plan rest ih =>
    have subset : plan.forced ⊆ pool.proofs.map Appeal.claim := by
      rw [pool.claims]
      intro f mem
      exact available (List.mem_append_left _ mem)
    obtain ⟨selected, picked⟩ := pick_exists subset
    obtain ⟨claims, members⟩ := pick_members picked
    have checked := forest_of_subset pool.checked members
    let residualVector : GoalVector ctx (plan.prime.toList ++ residuals rest) :=
      residuals_cons plan rest ▸ input
    let split := residualVector.split plan.prime.toList (residuals rest)
    obtain ⟨tail, routed⟩ := ih split.2 (fun _ mem => available (List.mem_append_right _ mem))
    change routePlans pool rest (GoalVector.split plan.prime.toList (residuals rest)
      (residuals_cons plan rest ▸ input)).2 = some tail at routed
    exact ⟨.cons ⟨split.1, ⟨selected, claims, checked⟩⟩ tail, by
      simp [routePlans, picked, FormulaVector.check, claims, checked, routed, split, residualVector]⟩

theorem partitionUrewriteAll_ordered {ctx : Context} {old current : Goals}
    (lengths : old.length = current.length) (input : GoalVector ctx current) :
    (partitionUrewriteAll old current lengths input).residualProofs = input.proofs := by
  induction old generalizing current with
  | nil =>
    cases current with
    | nil =>
      have empty := input.proofs_length
      change [] = input.proofs
      exact (List.length_eq_zero_iff.mp empty).symm
    | cons _ _ => cases lengths
  | cons before old ih =>
    cases current with
    | nil => cases lengths
    | cons after current =>
      change (input.split [after] current).1.proofs ++
        (partitionUrewriteAll old current (Nat.succ.inj lengths)
          (input.split [after] current).2).residualProofs = input.proofs
      rw [ih (Nat.succ.inj lengths)]
      exact GoalVector.split_join_proofs (front := [after]) (back := current) input

end Silmaril.Milawa.Level11.Rewrite.Proofs
