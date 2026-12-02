module

public import Silmaril.Logic.Milawa.Level10.Typed.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Ordered.Thms
public import Silmaril.Logic.Milawa.RulePremises.Thms

public section

namespace Silmaril.Milawa.Level10.Typed.Proofs

open OrderedRewrite (Batch)
open Level1 (Appeal)

theorem buildRecord_of_guard {ctx : Context} {fields : PlanFields} {steps : Batch}
    {children : List Appeal} (guard : recordGuard ctx fields steps children = true)
    (arity : Level8.TraceArities ctx) (facts : steps.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx children = true) :
    ∃ witness, buildRecord ctx fields steps children = some witness ∧
      Level1.level.Accepts ctx witness steps.goal := by
  have source : steps.guard ctx children = true := (Bool.and_eq_true_iff.mp guard).2
  obtain ⟨witness, built, accepted⟩ := steps.build_of_guard source arity facts checked
  exact ⟨witness, by simp [buildRecord, guard, built], accepted⟩

theorem buildRecord_of_contradiction_head {ctx : Context} {fields : PlanFields} {term : Term}
    {box : Level8.Hypbox} {trace : Level8.EqTrace.Tree} {rest : List Level8.CcStep}
    {children : List Appeal}
    (guard : recordGuard ctx fields ⟨⟨term, box, .contradiction trace⟩, rest⟩ children = true)
    (arity : Level8.TraceArities ctx) (facts : Level8.CcStepContradictionFacts ctx box trace)
    (tailFacts : ∀ step ∈ rest, step.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx children = true) :
    let steps : Batch := ⟨⟨term, box, .contradiction trace⟩, rest⟩
    ∃ witness, buildRecord ctx fields steps children = some witness ∧
      Level1.level.Accepts ctx witness steps.goal := by
  have source := (Bool.and_eq_true_iff.mp guard).2
  obtain ⟨witness, built, accepted⟩ :=
    OrderedRewrite.buildContradiction_of_guard source arity facts tailFacts checked
  exact ⟨witness, by simp [buildRecord, guard, built], accepted⟩

private theorem recordGuard_fields {ctx : Context} {fields : PlanFields} {steps : Batch}
    {children : List Appeal} (guard : recordGuard ctx fields steps children = true) :
    Level8.clause fields.prime = steps.premises.residual ∧ fields.forced = steps.premises.forced ∧
      children.map Appeal.claim = steps.premises.ordered := by
  simp only [recordGuard, recordShape, Bool.and_eq_true, beq_iff_eq] at guard
  obtain ⟨⟨⟨⟨⟨_, _⟩, forced⟩, _⟩, residual⟩, source⟩ := guard
  exact ⟨residual, forced, Level8.ccsteps_ordered_of_guard source⟩

theorem ordered_of_recordGuard {ctx : Context} {fields : PlanFields} {steps : Batch}
    {children : List Appeal} (guard : recordGuard ctx fields steps children = true) :
    children.map Appeal.claim = orderedPremises fields.prime fields.forced := by
  obtain ⟨residual, forced, ordered⟩ := recordGuard_fields guard
  rw [ordered]
  change steps.premises.residual.toList ++ steps.premises.forced =
    (Level8.clause fields.prime).toList ++ fields.forced
  rw [residual, forced]

theorem split_of_recordGuard {ctx : Context} {fields : PlanFields} {steps : Batch}
    {children : List Appeal} (guard : recordGuard ctx fields steps children = true) :
    let split := steps.premises.split children
    split.1.map Appeal.claim = Level8.clause fields.prime ∧
      split.2.map Appeal.claim = fields.forced := by
  obtain ⟨residual, forced, ordered⟩ := recordGuard_fields guard
  rw [residual, forced]
  exact steps.premises.split_claims Appeal.claim children ordered

private theorem checkedChildren_of_derives {ctx : Context} {claims : List Formula}
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ children : List Appeal, children.map Appeal.claim = claims ∧
      Appeal.checkForest ctx children = true := by
  induction claims with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons first rest ih =>
    obtain ⟨head, headOK⟩ := Level1.derives_witness (proved first List.mem_cons_self)
    obtain ⟨checked, claim⟩ := Level1.accepts_iff.mp headOK
    obtain ⟨tail, ordered, tailOK⟩ := ih (fun f member => proved f (List.mem_cons_of_mem _ member))
    exact ⟨head :: tail, by simp [claim, ordered], by simp [Appeal.checkForest, checked, tailOK]⟩

theorem buildRecord_from_claims {ctx : Context} {fields : PlanFields} {steps : Batch}
    {claims : List Formula} (guard : recordClaimsGuard ctx fields steps claims = true)
    (arity : Level8.TraceArities ctx) (facts : steps.rewriteFacts ctx)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (children : List Appeal) (witness : Appeal),
      children.map Appeal.claim = claims ∧ buildRecord ctx fields steps children = some witness ∧
      Level1.level.Accepts ctx witness steps.goal := by
  obtain ⟨children, sameClaims, checked⟩ := checkedChildren_of_derives proved
  have source : recordGuard ctx fields steps children = true := by
    simpa only [recordGuard, steps.guard_claims ctx children, sameClaims, recordClaimsGuard] using guard
  obtain ⟨witness, built, accepted⟩ := buildRecord_of_guard source arity facts checked
  exact ⟨children, witness, sameClaims, built, accepted⟩

theorem build_of_guard {ctx : Context} {worlds : List World} {input : RuleAppeal}
    {steps : Batch} (recomputed : recomputedBatch ctx worlds input = some steps)
    (guard : linkedGuard ctx worlds input = true)
    (arity : Level8.TraceArities ctx) (facts : steps.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx input.children = true) :
    ∃ witness, build ctx worlds input = some witness ∧
      Level1.level.Accepts ctx witness input.conclusion := by
  have ⟨root, record⟩ : input.conclusion = steps.goal ∧
      recordGuard ctx input.plan.fields steps input.children = true := by
    simpa [linkedGuard, recomputed] using guard
  obtain ⟨witness, built, accepted⟩ := buildRecord_of_guard record arity facts checked
  exact ⟨witness, by simp [build, recomputed, root, built], by rwa [root]⟩

end Silmaril.Milawa.Level10.Typed.Proofs
