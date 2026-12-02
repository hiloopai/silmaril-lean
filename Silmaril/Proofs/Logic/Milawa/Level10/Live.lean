module

public import Silmaril.Logic.Milawa.Level10.Live.Defs
public import Silmaril.Logic.Milawa.Level10.Typed.Thms
public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Record.Thms
public import Silmaril.Logic.Milawa.World.Thms

public section

namespace Silmaril.Milawa.Level10.Live.Proofs

open OrderedRewrite (Batch)
open Level1 (Appeal)
open ClauseRewrite.Live (Control StepRecord)

theorem compute_spec {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {steps : Batch} (computed : compute ctx worlds index plan = some steps) :
    ∃ world, World.resolve ctx index worlds = some world ∧ World.valid ctx world = true ∧
      sweep (Control.fromWorld ctx world plan.fields.theoryName) plan.fields.original [] [] =
        some (steps.first :: steps.rest) ∧
      ∀ stored, plan.record = some stored → stored.map StepRecord.toStep = steps.first :: steps.rest := by
  cases resolved : World.resolve ctx index worlds with
  | none => simp [compute, resolved] at computed
  | some world =>
    have found := World.resolve_iff.mp resolved
    obtain ⟨_, shape, arity, environment⟩ := World.find_ok found.1 found.2
    have valid : World.valid ctx world = true := by simp [World.valid, shape, arity, environment]
    unfold compute at computed
    simp only [resolved, Option.bind_eq_bind, Option.bind_some] at computed
    split at computed
    · contradiction
    cases swept : sweep (Control.fromWorld ctx world plan.fields.theoryName) plan.fields.original [] [] with
    | none => simp [swept] at computed
    | some record =>
      simp only [swept, Option.bind_some] at computed
      split at computed
      · contradiction
      rename_i compatible
      cases record with
      | nil => simp [Batch.ofList] at computed
      | cons head tail =>
        cases computed
        refine ⟨world, rfl, valid, swept, ?_⟩
        intro stored slow
        have exactRecord : (head :: tail).mapM StepRecord.ofStep = some stored := by
          simpa [Plan.recordMatches, slow] using compatible
        exact StepRecord.decode_steps exactRecord

theorem record_of_guard {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {goal : Formula} {claims : List Formula}
    (guard : claimsGuard ctx worlds index plan goal claims = true) :
    ∃ steps, compute ctx worlds index plan = some steps ∧ goal = steps.goal ∧
      Typed.recordClaimsGuard ctx plan.fields steps claims = true := by
  cases computed : compute ctx worlds index plan with
  | none => simp [claimsGuard, computed] at guard
  | some steps => exact ⟨steps, rfl, by simpa [claimsGuard, computed] using guard⟩

theorem ordered_of_guard {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {goal : Formula} {claims : List Formula} (guard : claimsGuard ctx worlds index plan goal claims = true) :
    claims = orderedPremises plan.fields.prime plan.fields.forced := by
  obtain ⟨steps, _, _, typed⟩ := record_of_guard guard
  simp only [Typed.recordClaimsGuard, Typed.recordShape, Batch.claimGuard, Bool.and_eq_true,
    beq_iff_eq] at typed
  have tail := typed.1.1.1.2
  have residual := typed.1.2
  rw [typed.2.2]
  change steps.premises.residual.toList ++ steps.premises.forced =
    (Level8.clause plan.fields.prime).toList ++ plan.fields.forced
  rw [residual, tail]

theorem build_from_claims {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {goal : Formula} {claims : List Formula} {steps : Batch}
    (computed : compute ctx worlds index plan = some steps)
    (guard : claimsGuard ctx worlds index plan goal claims = true)
    (arity : Level8.TraceArities ctx) (facts : BuildFacts ctx steps)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (children : List Appeal) (witness : Appeal),
      children.map Appeal.claim = claims ∧ build ctx worlds index plan goal children = some witness ∧
      Level1.level.Accepts ctx witness goal := by
  have ⟨root, record⟩ : goal = steps.goal ∧ Typed.recordClaimsGuard ctx plan.fields steps claims = true := by
    simpa [claimsGuard, computed] using guard
  obtain ⟨children, order, checked⟩ := Typed.checkedChildren_of_derives proved
  have source : Typed.recordGuard ctx plan.fields steps children = true := by
    simpa only [Typed.recordGuard, steps.guard_claims, order, Typed.recordClaimsGuard] using record
  have witness : ∃ proof, Typed.buildRecord ctx plan.fields steps children = some proof ∧
      Level1.level.Accepts ctx proof steps.goal := by
    rcases steps with ⟨⟨term, box, evidence⟩, rest⟩
    cases evidence with
    | rewrite trace => exact Typed.buildRecord_of_guard source arity facts checked
    | contradiction trace => exact Typed.buildRecord_of_contradiction_head source arity facts.1 facts.2 checked
  obtain ⟨proof, built, accepted⟩ := witness
  exact ⟨children, proof, order, by simp [build, computed, root, built], root ▸ accepted⟩

end Silmaril.Milawa.Level10.Live.Proofs
