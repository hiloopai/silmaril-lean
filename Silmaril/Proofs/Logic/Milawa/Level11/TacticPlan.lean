module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.TacticPlan.Defs

public section

namespace Silmaril.Milawa.Level11.Rewrite.Conditional.TacticPlan.Proofs

open ClauseRewrite.Live (StepRecord)
open OrderedRewrite (Batch)

theorem project_spec {original : Clause} {theory : String} {fast : Bool} {batch : Batch}
    {plan : Level10.Live.Plan} (projected : project original theory fast batch = some plan) :
    let steps := batch.first :: batch.rest
    let summary := Level10.Live.Fast.Summary.ofSteps [] steps
    plan.fields = ⟨original, summary.prime, theory, Silmaril.Milawa.keepLast summary.forced⟩ ∧
      (if fast then plan.record = none
       else ∃ record, steps.mapM StepRecord.ofStep = some record ∧ plan.record = some record) := by
  cases fast with
  | false =>
    cases records : (batch.first :: batch.rest).mapM StepRecord.ofStep with
    | none => simp [project, records] at projected
    | some record =>
      simp [project, records] at projected
      subst plan
      exact ⟨rfl, record, records, rfl⟩
  | true =>
    simp [project] at projected
    subst plan
    exact ⟨rfl, rfl⟩

theorem make_spec {ctx : Context} {worlds : List World} {index : Nat} {theory : String}
    {fast : Bool} {original : Clause} {out : Plan} :
    make ctx worlds index theory fast original = some out ↔
      let live := Level9.Mixed.worldContext ctx worlds index
      inScope worlds index theory original = true ∧
      ∃ batch plan, Level10.Live.compute live worlds index (seed original theory) = some batch ∧
        project original theory fast batch = some plan ∧
        (Plan.live plan).sourceOk live worlds index = true ∧ classify plan = out := by
  cases scope : inScope worlds index theory original <;>
    simp [make, scope, Option.bind_eq_bind, Option.bind_eq_some_iff]

theorem failed_spec {ctx : Context} {worlds : List World} {index : Nat} {theory : String}
    {fast : Bool} {original failed : Clause}
    (made : make ctx worlds index theory fast original = some (.failed failed)) :
    let live := Level9.Mixed.worldContext ctx worlds index
    ∃ batch plan, Level10.Live.compute live worlds index (seed original theory) = some batch ∧
      project original theory fast batch = some plan ∧
      (Plan.live plan).sourceOk live worlds index = true ∧
      plan.fields.prime.reverse = original ∧ failed = original := by
  obtain ⟨_, batch, plan, computed, projected, accepted, classified⟩ := make_spec.mp made
  have originalEq := congrArg Level10.PlanFields.original (project_spec projected).1
  by_cases progress : plan.fields.prime.reverse = plan.fields.original
  · have failedEq : plan.fields.original = failed := by simpa [classify, progress] using classified
    exact ⟨batch, plan, computed, projected, accepted, progress.trans originalEq,
      failedEq.symm.trans originalEq⟩
  · simp [classify, progress] at classified

theorem progressed_spec {ctx : Context} {worlds : List World} {index : Nat} {theory : String}
    {fast : Bool} {original : Clause} {plan : Level10.Live.Plan}
    (made : make ctx worlds index theory fast original = some (.live plan)) :
    plan.fields.original = original ∧ plan.fields.theoryName = theory ∧
      plan.fields.prime.reverse ≠ original ∧
      (Plan.live plan).sourceOk (Level9.Mixed.worldContext ctx worlds index) worlds index = true := by
  obtain ⟨_, _, candidate, _, projected, accepted, classified⟩ := make_spec.mp made
  have originalEq := congrArg Level10.PlanFields.original (project_spec projected).1
  have theoryEq := congrArg Level10.PlanFields.theoryName (project_spec projected).1
  by_cases progress : candidate.fields.prime.reverse = candidate.fields.original
  · simp [classify, progress] at classified
  · have same : candidate = plan := by simpa [classify, progress] using classified
    subst plan
    exact ⟨originalEq, theoryEq, fun h => progress (h.trans originalEq.symm), accepted⟩

end Silmaril.Milawa.Level11.Rewrite.Conditional.TacticPlan.Proofs
