module

public import Silmaril.Logic.Milawa.Level9.Mixed.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level9.Mixed

public section

namespace Silmaril.Milawa.Level9.Mixed

theorem worldContext_tables (ctx : Context) (worlds : List World) (index : Nat) :
    let live := worldContext ctx worlds index
    live.axioms = ctx.axioms ∧ live.theorems = ctx.theorems ∧ live.arities = ctx.arities :=
  ⟨rfl, rfl, rfl⟩

theorem worldContext_defs {ctx : Context} {worlds : List World} {index : Nat} {world : World}
    (found : World.find index worlds = some world) :
    (worldContext ctx worlds index).definitions = world.defs := by
  simp [worldContext, Level8.Mixed.localContext, found]

theorem worldContext_resolve (ctx : Context) (worlds : List World) (index : Nat) :
    World.resolve (worldContext ctx worlds index) index worlds = World.resolve ctx index worlds :=
  rfl

theorem worldContext_derives_iff {ctx : Context} {worlds : List World} {index : Nat} {claim : Formula} :
    Level1.Derives (worldContext ctx worlds index) claim ↔ Level1.Derives ctx claim :=
  Proofs.worldDerivesIff

theorem tail_rewrite_facts {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {steps : OrderedRewrite.Batch} {claims : List Formula}
    (guard : steps.claimGuard ctx claims = true) :
    ∀ step ∈ steps.rest, step.rewriteFacts ctx :=
  Proofs.tailRewriteFacts ready guard

theorem rewrite_batch_facts {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {steps : OrderedRewrite.Batch} {claims : List Formula} {trace : Level8.Trace}
    (head : steps.first.evidence = .rewrite trace) (guard : steps.claimGuard ctx claims = true) :
    steps.rewriteFacts ctx :=
  Proofs.rewriteBatchFacts ready head guard

theorem urewrite_witness {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {worlds : List World} {goal : Formula} {claims : List Formula} {e : Wrapper.UrewriteExtras}
    (guard : urewriteGuard worlds ctx goal claims e = true)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (computed : Live.Computation) (child proof : Level1.Appeal),
      Live.compute (worldContext ctx worlds e.worldIndex) worlds e.worldIndex e.theoryName
        e.original = some computed ∧
      [child.claim] = claims ∧
      computed.build (worldContext ctx worlds e.worldIndex) e.result child = some proof ∧
      Level1.level.Accepts ctx proof goal :=
  Proofs.urewriteWitness ready guard proved

theorem step_inherited {ctx : Context} {worlds : List World} {defs : List Definition}
    {method : Level1.Method} {claim : Formula} {children : List Formula}
    {extras : Level8.Mixed.Extras} (fallback : method ≠ Wrapper.localMethod) :
    sourceStep ctx worlds defs method claim children (.inherited extras) =
      Level8.Mixed.sourceStep ctx defs method claim children extras := by
  simp [sourceStep, Wrapper.step, Level8.Mixed.sourceStep, fallback]

theorem check_step_derives {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {worlds : List World} {defs : List Definition} {method : Level1.Method} {claim : Formula}
    {children : List Formula} {extras : Extras}
    (guard : sourceStep ctx worlds defs method claim children extras = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.checkStepDerives ready guard proved

theorem Tree.derives_of_checked {Payload : Type} {ctx : Context}
    (step : Level1.Method → Formula → List Formula → Payload → Bool)
    (derive : ∀ method f children e, step method f children e = true →
      (∀ child ∈ children, Level1.Derives ctx child) → Level1.Derives ctx f)
    (core : Tree Payload) (checked : core.checkTree step = true) :
    Level1.Derives ctx core.claim :=
  Proofs.treeDerives step derive core checked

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

end Silmaril.Milawa.Level9.Mixed
