module

public import Silmaril.Logic.Milawa.Level10.Mixed.Defs
import Silmaril.Logic.Milawa.Level10.Live.Thms
import Silmaril.Logic.Milawa.Level10.Fail.Thms
import Silmaril.Logic.Milawa.Level10.Wrapper.Thms
import Silmaril.Logic.Milawa.Level9.Mixed.Thms
import Silmaril.Logic.Milawa.Level8.Mixed.Thms
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms
import Silmaril.Logic.Milawa.ClauseRules.Level7.Context.Thms

public section

namespace Silmaril.Milawa.Level10.Mixed.Proofs

open Level9.Mixed (Tree worldContext)
open OrderedRewrite (Batch)

theorem buildFacts {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {steps : Batch} {claims : List Formula} (guard : steps.claimGuard ctx claims = true) :
    Live.BuildFacts ctx steps := by
  rcases steps with ⟨⟨term, box, evidence⟩, rest⟩
  cases evidence with
  | rewrite trace =>
    exact Level9.Mixed.rewrite_batch_facts ready (trace := trace) rfl guard
  | contradiction trace =>
    have headGuard : (Level8.CcStep.mk term box (.contradiction trace)).guard ctx = true := by
      simp only [Batch.claimGuard, Bool.and_eq_true] at guard
      exact guard.1.1.1.2
    exact ⟨Level8.ccstep_contradiction_facts_of_guard
      (Level8.Wrapper.SourceContext.toLevel7 ready).toLevel6 headGuard,
      Level9.Mixed.tail_rewrite_facts ready guard⟩

theorem crewriteWitness {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {worlds : List World} {goal : Formula} {claims : List Formula}
    {e : Wrapper.PlanExtras Live.Plan} (guard : crewriteGuard worlds ctx goal claims e = true)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (children : List Level1.Appeal) (proof : Level1.Appeal),
      children.map Level1.Appeal.claim = claims ∧
      claims = orderedPremises e.plan.fields.prime e.plan.fields.forced ∧
      Live.build (worldContext ctx worlds e.worldIndex) worlds e.worldIndex e.plan goal children =
        some proof ∧ Level1.level.Accepts ctx proof goal := by
  let live := worldContext ctx worlds e.worldIndex
  have liveReady : Wrapper.SourceContext live := Level8.Mixed.sourceContext_local ready _
  change Live.claimsGuard live worlds e.worldIndex e.plan goal claims = true at guard
  obtain ⟨steps, computed, _, record⟩ := Live.record_of_guard guard
  have batch : steps.claimGuard live claims = true := (Bool.and_eq_true_iff.mp record).2
  obtain ⟨children, proof, order, built, accepted⟩ := Live.build_from_claims computed guard
    (Level8.Mixed.traceArities_of_context liveReady) (buildFacts liveReady batch)
    (fun f hf => Level9.Mixed.worldContext_derives_iff.mpr (proved f hf))
  exact ⟨children, proof, order, Live.ordered_of_guard guard, built,
    Level8.Mixed.local_accepts_iff.mp accepted⟩

theorem checkStepDerives {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {worlds : List World} {defs : List Definition} {method : Level1.Method} {claim : Formula}
    {children : List Formula} {extras : Extras}
    (guard : sourceStep ctx worlds defs method claim children extras = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  unfold sourceStep Wrapper.step at guard
  split at guard
  · cases extras <;> try contradiction
    · obtain ⟨_, _, _, _, _, accepted⟩ := crewriteWitness ready guard proved
      exact Level1.level_contract accepted
    · obtain ⟨_, _, _, accepted⟩ := Fail.build_from_claims guard proved
      exact Level1.level_contract accepted
  · cases extras <;> try contradiction
    exact Level9.Mixed.check_step_derives ready guard proved

theorem checkTreeDerives {ctx : Context} (ready : Wrapper.SourceContext ctx)
    (worlds : List World) (defs : List Definition) (core : Core)
    (checked : checkTree ctx worlds defs core = true) : Level1.Derives ctx core.claim :=
  Tree.derives_of_checked (sourceStep ctx worlds defs)
    (fun _ _ _ _ => checkStepDerives ready) core checked

theorem checkWitness {ctx : Context} {input : Appeal} (accepted : proofp ctx input = true) :
    ∃ proof, Level1.level.Accepts ctx proof input.claim := by
  obtain ⟨_, _, e, _, ⟨ready, _, _⟩, _, claim, checked⟩ :=
    (Wrapper.proofp_iff coreChecks ctx input).mp accepted
  change input.claim = e.core.claim at claim
  rw [claim]
  exact Level1.derives_witness (checkTreeDerives ready e.worlds e.defs e.core checked)

end Silmaril.Milawa.Level10.Mixed.Proofs
