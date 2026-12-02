module

public import Silmaril.Logic.Milawa.Level11.Mixed.Defs
public import Silmaril.Logic.Milawa.Level11.Envelope.Compiler.Thms
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level10.Mixed.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.Mixed

public section

namespace Silmaril.Milawa.Level11.Mixed

/-- A Level 11 envelope over a concrete Level 10 core preserves that
core's acceptance under retagging, with its claim and both spines intact. -/
theorem proofp_level10 {ctx : Context} {input : Level10.Mixed.Appeal}
    (accepted : Envelope.proofp Level10.Mixed.coreChecks ctx input = true) :
    Level10.Mixed.level.Accepts ctx { input with method := "LEVEL10.PROOFP" } input.claim :=
  Level10.Mixed.accepts_iff.mpr
    ⟨((Envelope.proofp_level10_iff _ _ _).mp accepted).2.2, rfl⟩

theorem step_inherited {ctx : Context} {worlds : List World} {defs : List Definition}
    {method : Level1.Method} {claim : Formula} {children : List Formula}
    {extras : Level10.Mixed.Extras} (fallback : method ≠ Envelope.localMethod) :
    sourceStep ctx worlds defs method claim children (.inherited extras) =
      Level10.Mixed.sourceStep ctx worlds defs method claim children extras := by
  simp [sourceStep, fallback]

theorem step_skeleton_iff (ctx : Context) (worlds : List World) (defs : List Definition)
    (history : Level11.Skeleton) (claim : Formula) (children : List Formula) :
    sourceStep ctx worlds defs Envelope.localMethod claim children (.skeleton history) = true ↔
      Envelope.SkeletonGuard (Envelope.compilerTacticChecks ctx) ctx worlds
        (Envelope.compilerTrace history) claim children :=
  (Envelope.compilerSkeletonOk_iff ctx worlds history claim children).symm.trans
    (Envelope.skeletonOk_iff _ _ _ _ _ _)

theorem skeleton_witness {ctx : Context} (ready : Envelope.SourceContext ctx)
    {history : Level11.Skeleton} {claim : Formula} {claims : List Formula} {worlds : List World}
    (guard : Level11.sourceAccepts ctx "TACTIC.COMPILE-SKELETON" history claim claims worlds = true)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (children : GoalVector ctx history.goals) (previous : GoalVector ctx history.originalGoals)
      (proof : Level1.Appeal), children.proofs.map Level1.Appeal.claim = claims ∧
      proof ∈ previous.proofs ∧ Level1.level.Accepts ctx proof claim :=
  Proofs.skeletonWitness ready guard proved

theorem check_step_derives {ctx : Context} (ready : Envelope.SourceContext ctx)
    {worlds : List World} {defs : List Definition} {method : Level1.Method} {claim : Formula}
    {children : List Formula} {extras : Extras}
    (guard : sourceStep ctx worlds defs method claim children extras = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.checkStepDerives ready guard proved

theorem check_tree_derives {ctx : Context} (ready : Envelope.SourceContext ctx)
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

end Silmaril.Milawa.Level11.Mixed
