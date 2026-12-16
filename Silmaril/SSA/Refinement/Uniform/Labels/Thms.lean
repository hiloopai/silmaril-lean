module

public import Silmaril.SSA.Refinement.Uniform.Labels.Defs
public import Silmaril.SSA.Refinement.Uniform.Fiber.Thms
import Silmaril.Proofs.SSA.Refinement.Uniform.Labels

/-!
# The unrestricted outer label rule fails under progress

Extends Silmaril’s `LocalPoolUniformity.Labels` to designated syntax with a silent loop.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Labels

open _root_.SSA.Ref _root_.SSA.Designated.SC _root_.SSA.Designated.Ref

theorem sourceDen (γ : model.toInterpretation.env []) : source.den γ = linked :=
  Proofs.sourceDen γ

theorem targetDen (γ : model.toInterpretation.env []) : target.den γ = ranked :=
  Proofs.targetDen γ

theorem roundLDen (γ : model.toInterpretation.env []) (x : ℤ) : roundL.den γ x = projected x :=
  Proofs.roundLDen γ x

theorem roundRDen (γ : model.toInterpretation.env []) (x : ℤ) : roundR.den γ x = ranked () :=
  Proofs.roundRDen γ x

theorem feedbackLDen (γ : model.toInterpretation.env []) (x : ℤ) : feedbackL.den γ x = Tree.dagger linked x :=
  Proofs.feedbackLDen γ x

theorem feedbackRDen (γ : model.toInterpretation.env []) (x : ℤ) : feedbackR.den γ x = Tree.dagger ranked () :=
  Proofs.feedbackRDen γ x

theorem pureErase : erase.Pure := .lam (.app .unit .stoup)

theorem losesName : ¬ erase.KeepsNames M :=
  Proofs.losesName

theorem validErase : CValidLab K erase M :=
  Proofs.validErase

theorem validExit : CValidLab K exit K :=
  Proofs.validExit

theorem validSource : CValidLab (.prod K M) source M :=
  Proofs.validSource

theorem validTarget : CValidLab (.prod K K) target K :=
  Proofs.validTarget

theorem validFeedbackL : CValidLab K feedbackL M :=
  Proofs.validFeedbackL

theorem validFeedbackR : CValidLab K feedbackR M :=
  Proofs.validFeedbackR

theorem roundEq : CEqLab equality (.prod K K) roundL roundR M :=
  Proofs.roundEq

theorem feedbackNe : ¬ CEqLab equality K feedbackL feedbackR M :=
  Proofs.feedbackNe

/-- The unrestricted semantic obligation for the designated outer rule is false. -/
theorem notUnif : ¬ equality.Unif :=
  fun h => feedbackNe (Designated.SC.CEqLab.fixUnif equivariant w1 h pureErase
    validExit validSource validTarget validErase roundEq)

/-- Name-preserving uniformity still holds on exactly this machine. -/
theorem unifN : equality.UnifN :=
  Designated.SC.EqSem.pool_unifN thr equivariant noInvent w1 localAct

/-- Finitely many states with each image and part suffice. -/
theorem unifFinite : equality.UnifOn (fun _ J τ => FiniteFibers J τ) :=
  designated_finite unifN

/-- The label square also passes all five run comparisons. -/
theorem roundRuns (γ : model.toInterpretation.env []) (x : ℤ) (q : LPart ℤ World Formula)
    (D : Finset ℤ) (hq : q ∈ M.at γ x) (hx : supp γ ∪ supp x ⊆ D) (hp : supp q.1 ⊆ D) :
    Pool.EquivRet machine sem D (roundL.den γ x) (roundR.den γ x) q.1 :=
  Proofs.roundRuns γ x q D hq hx hp

/-- The corresponding forward R0 conclusion already fails at one legal input. -/
theorem feedbackNotLeRet :
    ¬ Pool.LeRet machine sem {0} (feedbackL.den () 0) (feedbackR.den () 0) initial :=
  Proofs.feedbackNotLeRet

end Labels

end SSA.Refinement.Uniform
