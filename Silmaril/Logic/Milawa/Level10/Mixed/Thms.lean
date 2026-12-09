module

public import Silmaril.Logic.Milawa.Level10.Mixed.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
public import Silmaril.Logic.Milawa.Level10.Fail.Thms
import Silmaril.Logic.Milawa.Level10.Live.Thms
import Silmaril.Logic.Milawa.Level8.Mixed.Thms
import Silmaril.Proofs.Logic.Milawa.Level10.Mixed

public section

namespace Silmaril.Milawa.Level10.Mixed

open Level9.Mixed (worldContext)

theorem build_facts_of_guard {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {steps : OrderedRewrite.Batch} {claims : List Formula}
    (guard : steps.claimGuard ctx claims = true) : Live.BuildFacts ctx steps :=
  Proofs.buildFacts ready guard

/-- The accepted plan identifies its batch and supplies all recipe facts
in the selected world's context. -/
theorem crewrite_record_of_guard {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {worlds : List World} {goal : Formula} {claims : List Formula}
    {e : Wrapper.PlanExtras Live.Plan} (guard : crewriteGuard worlds ctx goal claims e = true) :
    let live := worldContext ctx worlds e.worldIndex
    ∃ steps, Live.compute live worlds e.worldIndex e.plan = some steps ∧ goal = steps.goal ∧
      Typed.recordClaimsGuard live e.plan.fields steps claims = true ∧ Live.BuildFacts live steps :=
  let ⟨steps, computed, root, record⟩ := Live.record_of_guard guard
  ⟨steps, computed, root, record, build_facts_of_guard (Level8.Mixed.sourceContext_local ready _)
    (Bool.and_eq_true_iff.mp record).2⟩

theorem crewrite_witness {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {worlds : List World} {goal : Formula} {claims : List Formula}
    {e : Wrapper.PlanExtras Live.Plan} (guard : crewriteGuard worlds ctx goal claims e = true)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (children : List Level1.Appeal) (proof : Level1.Appeal),
      children.map Level1.Appeal.claim = claims ∧
      claims = orderedPremises e.plan.fields.prime e.plan.fields.forced ∧
      Live.build (worldContext ctx worlds e.worldIndex) worlds e.worldIndex e.plan goal children =
        some proof ∧ Level1.level.Accepts ctx proof goal :=
  Proofs.crewriteWitness ready guard proved

/-- The plan compiler's FAIL arm uses the caller's tables and the decoded
world index and original clause. -/
theorem step_crewriteFail (ctx : Context) (worlds : List World) (defs : List Definition)
    (claim : Formula) (children : List Formula) (e : Wrapper.PlanExtras Fail.Plan) :
    sourceStep ctx worlds defs Wrapper.localMethod claim children (.crewriteFail e) =
      Fail.claimsGuard ctx worlds e.worldIndex e.plan claim children := by
  simp [sourceStep, Wrapper.step]

theorem step_inherited {ctx : Context} {worlds : List World} {defs : List Definition}
    {method : Level1.Method} {claim : Formula} {children : List Formula}
    {extras : Level9.Mixed.Extras} (fallback : method ≠ Wrapper.localMethod) :
    sourceStep ctx worlds defs method claim children (.inherited extras) =
      Level9.Mixed.sourceStep ctx worlds defs method claim children extras := by
  simp [sourceStep, Wrapper.step, Level9.Mixed.sourceStep, fallback]

theorem check_step_derives {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {worlds : List World} {defs : List Definition} {method : Level1.Method} {claim : Formula}
    {children : List Formula} {extras : Extras}
    (guard : sourceStep ctx worlds defs method claim children extras = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.checkStepDerives ready guard proved

theorem check_tree_derives {ctx : Context} (ready : Wrapper.SourceContext ctx)
    (worlds : List World) (defs : List Definition) (core : Core)
    (checked : checkTree ctx worlds defs core = true) : Level1.Derives ctx core.claim :=
  Proofs.checkTreeDerives ready worlds defs core checked

theorem accepts_iff {ctx : Context} {input : Appeal} {claim : Formula} :
    level.Accepts ctx input claim ↔ proofp ctx input = true ∧ input.claim = claim := by
  by_cases checked : proofp ctx input = true <;> simp [Level.Accepts, level, checked]

theorem check_witness {ctx : Context} {input : Appeal} {claim : Formula}
    (accepted : level.Accepts ctx input claim) :
    ∃ proof, Level1.level.Accepts ctx proof claim :=
  (accepts_iff.mp accepted).2 ▸ Proofs.checkWitness (accepts_iff.mp accepted).1

theorem level_contract : level.Contract :=
  fun accepted => let ⟨_, checked⟩ := check_witness accepted; Level1.level_contract checked

theorem check_sound {ctx : Context} {input : Appeal} {claim : Formula}
    {interpret : Interpretation} (accepted : level.Accepts ctx input claim)
    (compatible : Level1.Compatible interpret) (satisfies : ctx.Satisfies interpret) :
    claim.Valid interpret :=
  level_contract.sound accepted compatible satisfies

end Silmaril.Milawa.Level10.Mixed
