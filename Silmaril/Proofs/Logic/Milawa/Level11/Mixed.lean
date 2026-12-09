module

public import Silmaril.Logic.Milawa.Level11.Mixed.Defs
import Silmaril.Logic.Milawa.Level11.Envelope.Compiler.Thms
import Silmaril.Logic.Milawa.Level11.History.Thms
import Silmaril.Logic.Milawa.Level10.Mixed.Thms
import Silmaril.Logic.Milawa.Level10.Typed.Thms
import Silmaril.Logic.Milawa.Level9.Mixed.Thms

public section

namespace Silmaril.Milawa.Level11.Mixed.Proofs

open Level9.Mixed (Tree)

private theorem checkedMember {ctx : Context} {children : List Level1.Appeal}
    (valid : Level1.Appeal.checkForest ctx children = true) {proof : Level1.Appeal}
    (present : proof ∈ children) : proof.checkTree ctx = true := by
  induction children with
  | nil => contradiction
  | cons first rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp valid
    rcases List.mem_cons.mp present with rfl | mem
    · exact head
    · exact ih tail mem

theorem skeletonWitness {ctx : Context} (ready : Envelope.SourceContext ctx)
    {history : Level11.Skeleton} {claim : Formula} {claims : List Formula} {worlds : List World}
    (guard : Level11.sourceAccepts ctx "TACTIC.COMPILE-SKELETON" history claim claims worlds = true)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (children : GoalVector ctx history.goals) (previous : GoalVector ctx history.originalGoals)
      (proof : Level1.Appeal), children.proofs.map Level1.Appeal.claim = claims ∧
      proof ∈ previous.proofs ∧ Level1.level.Accepts ctx proof claim := by
  obtain ⟨_, source, ⟨oldClaims, original, member⟩, ordered⟩ := Level11.sourceAccepts_iff.mp guard
  obtain ⟨children, claimsEq, checked⟩ := Level10.Typed.checkedChildren_of_derives proved
  let input : GoalVector ctx history.goals :=
    ⟨children, beq_iff_eq.mpr (ordered.trans (congrArg some claimsEq.symm)), checked⟩
  obtain ⟨previous⟩ := Level11.Skeleton.history_witness ready.toCompilerContext source
    (ready.historyBridges history) input
  have outputOrder : goalFormulas history.originalGoals = some (previous.proofs.map Level1.Appeal.claim) :=
    beq_iff_eq.mp previous.matchesGoals_eq
  rw [original, Option.some.injEq] at outputOrder
  rw [outputOrder, List.mem_map] at member
  obtain ⟨proof, present, exactClaim⟩ := member
  exact ⟨input, previous, proof, claimsEq, present,
    Level1.accepts_iff.mpr ⟨checkedMember previous.checked present, exactClaim⟩⟩

theorem checkStepDerives {ctx : Context} (ready : Envelope.SourceContext ctx)
    {worlds : List World} {defs : List Definition} {method : Level1.Method} {claim : Formula}
    {children : List Formula} {extras : Extras}
    (guard : sourceStep ctx worlds defs method claim children extras = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  unfold sourceStep at guard
  split at guard
  · cases extras <;> try contradiction
    obtain ⟨_, _, _, _, _, accepted⟩ := skeletonWitness ready guard proved
    exact Level1.level_contract accepted
  · cases extras <;> try contradiction
    exact Level10.Mixed.check_step_derives ready.toLevel10 guard proved

theorem checkTreeDerives {ctx : Context} (ready : Envelope.SourceContext ctx)
    (worlds : List World) (defs : List Definition) (core : Core)
    (checked : checkTree ctx worlds defs core = true) : Level1.Derives ctx core.claim :=
  Tree.derives_of_checked (sourceStep ctx worlds defs)
    (fun _ _ _ _ => checkStepDerives ready) core checked

theorem checkWitness {ctx : Context} {input : Appeal} (accepted : proofp ctx input = true) :
    ∃ proof, Level1.level.Accepts ctx proof input.claim := by
  obtain ⟨_, _, e, _, ⟨ready, _, _⟩, _, claim, checked⟩ :=
    (Envelope.proofp_iff coreChecks ctx input).mp accepted
  change input.claim = e.core.claim at claim
  rw [claim]
  exact Level1.derives_witness (checkTreeDerives ready e.worlds e.defs e.core checked)

end Silmaril.Milawa.Level11.Mixed.Proofs
