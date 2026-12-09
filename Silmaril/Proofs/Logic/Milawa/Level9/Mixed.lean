module

public import Silmaril.Logic.Milawa.Level9.Mixed.Defs
import Silmaril.Logic.Milawa.Level9.Live.Thms
import Silmaril.Logic.Milawa.Level9.Wrapper.Thms
import Silmaril.Logic.Milawa.Level8.Mixed.Thms

public section

namespace Silmaril.Milawa.Level9.Mixed.Proofs

open Level8 (CcStep Trace)
open OrderedRewrite (Batch)

theorem tailRewriteFacts {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {steps : Batch} {claims : List Formula} (guard : steps.claimGuard ctx claims = true) :
    ∀ step ∈ steps.rest, step.rewriteFacts ctx := by
  simp only [Batch.claimGuard, Bool.and_eq_true, List.all_eq_true] at guard
  have chain := (Level8.compatibleFrom_iff _ _).mp guard.1.2
  intro step mem
  obtain ⟨trace, evidence⟩ := Level8.Mixed.compatible_rewrites chain step mem
  exact Level8.Mixed.rewrite_facts_of_guard ready evidence (guard.1.1.2 step mem)

theorem rewriteBatchFacts {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {steps : Batch} {claims : List Formula} {trace : Trace}
    (head : steps.first.evidence = .rewrite trace) (guard : steps.claimGuard ctx claims = true) :
    steps.rewriteFacts ctx := by
  have headGuard : steps.first.guard ctx = true := by
    simp only [Batch.claimGuard, Bool.and_eq_true] at guard
    exact guard.1.1.1.2
  intro step mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact Level8.Mixed.rewrite_facts_of_guard ready head headGuard
  · exact tailRewriteFacts ready guard step tail

theorem worldDerivesIff {ctx : Context} {worlds : List World} {index : Nat} {claim : Formula} :
    Level1.Derives (worldContext ctx worlds index) claim ↔ Level1.Derives ctx claim := by
  simp only [worldContext, Level1.derives_iff_checked, Level8.Mixed.local_accepts_iff]

theorem urewriteWitness {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {worlds : List World} {goal : Formula} {claims : List Formula} {e : Wrapper.UrewriteExtras}
    (guard : urewriteGuard worlds ctx goal claims e = true)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (computed : Live.Computation) (child proof : Level1.Appeal),
      Live.compute (worldContext ctx worlds e.worldIndex) worlds e.worldIndex e.theoryName
        e.original = some computed ∧
      [child.claim] = claims ∧
      computed.build (worldContext ctx worlds e.worldIndex) e.result child = some proof ∧
      Level1.level.Accepts ctx proof goal := by
  let live := worldContext ctx worlds e.worldIndex
  have liveReady : Wrapper.SourceContext live := Level8.Mixed.sourceContext_local ready _
  change Live.claimsGuard live worlds e.worldIndex e.theoryName e.original e.result goal claims =
    true at guard
  cases success : Live.compute live worlds e.worldIndex e.theoryName e.original with
  | none => simp [Live.claimsGuard, success] at guard
  | some computed =>
    obtain ⟨child, proof, order, built, accepted⟩ := Live.build_from_claims success guard liveReady
      (fun f hf => worldDerivesIff.mpr (proved f hf))
    exact ⟨computed, child, proof, rfl, order, built, Level8.Mixed.local_accepts_iff.mp accepted⟩

theorem checkStepDerives {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {worlds : List World} {defs : List Definition} {method : Level1.Method} {claim : Formula}
    {children : List Formula} {extras : Extras}
    (guard : sourceStep ctx worlds defs method claim children extras = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  unfold sourceStep Wrapper.step at guard
  split at guard
  · cases extras <;> try contradiction
    obtain ⟨_, _, _, _, _, _, accepted⟩ := urewriteWitness ready guard proved
    exact Level1.level_contract accepted
  · cases extras <;> try contradiction
    exact Level8.Mixed.check_step_derives ready guard proved

mutual
  theorem treeDerives {Payload : Type} {ctx : Context}
      (step : Level1.Method → Formula → List Formula → Payload → Bool)
      (derive : ∀ method f children e, step method f children e = true →
        (∀ child ∈ children, Level1.Derives ctx child) → Level1.Derives ctx f)
      (core : Tree Payload) (checked : core.checkTree step = true) :
      Level1.Derives ctx core.claim := by
    cases core with
    | node method claim children extras =>
      obtain ⟨localGuard, forest⟩ := Bool.and_eq_true_iff.mp checked
      exact derive _ _ _ _ localGuard (forestDerives step derive children forest)
  termination_by structural core

  private theorem forestDerives {Payload : Type} {ctx : Context}
      (step : Level1.Method → Formula → List Formula → Payload → Bool)
      (derive : ∀ method f children e, step method f children e = true →
        (∀ child ∈ children, Level1.Derives ctx child) → Level1.Derives ctx f)
      (cores : List (Tree Payload)) (checked : Tree.checkForest step cores = true) :
      ∀ f ∈ cores.map Tree.claim, Level1.Derives ctx f := by
    cases cores with
    | nil => simp
    | cons child rest =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp checked
      intro f mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact treeDerives step derive child head
      · exact forestDerives step derive rest tail f mem
  termination_by structural cores
end

theorem checkTreeDerives {ctx : Context} (ready : Wrapper.SourceContext ctx)
    (worlds : List World) (defs : List Definition) (core : Core)
    (checked : checkTree ctx worlds defs core = true) : Level1.Derives ctx core.claim :=
  treeDerives (sourceStep ctx worlds defs) (fun _ _ _ _ => checkStepDerives ready) core checked

theorem checkWitness {ctx : Context} {input : Appeal} (accepted : proofp ctx input = true) :
    ∃ proof, Level1.level.Accepts ctx proof input.claim := by
  obtain ⟨_, _, e, _, ⟨ready, _, _⟩, _, claim, checked⟩ :=
    (Wrapper.proofp_iff coreChecks ctx input).mp accepted
  change input.claim = e.core.claim at claim
  rw [claim]
  exact Level1.derives_witness (checkTreeDerives ready e.worlds e.defs e.core checked)

end Silmaril.Milawa.Level9.Mixed.Proofs
