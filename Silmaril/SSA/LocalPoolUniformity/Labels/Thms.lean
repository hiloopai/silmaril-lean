module

public import Silmaril.SSA.LocalPoolUniformity.Labels.Defs
import Silmaril.Proofs.SSA.LocalPoolUniformity.Labels

/-! Unrestricted uniformity fails for valid, closed labels of
**Neel Krishnaswami**'s concurrent SSA calculus. The pure map forgets
one name. Only the marked infinite observation separates the loops. -/

public section

namespace SSA.LocalPoolUniformity.Labels

open Nom SepAlg Ref
open scoped ProdAlg

theorem sourceDen (γ : model.env []) : source.den γ = linked := Proofs.sourceDen γ

theorem targetDen (γ : model.env []) : target.den γ = ranked := Proofs.targetDen γ

theorem roundLDen (γ : model.env []) (x : ℤ) : roundL.den γ x = projected x :=
  Proofs.roundLDen γ x

theorem roundRDen (γ : model.env []) (x : ℤ) : roundR.den γ x = ranked () :=
  Proofs.roundRDen γ x

theorem feedbackLDen (γ : model.env []) (x : ℤ) : feedbackL.den γ x = Tree.dagger linked x :=
  Proofs.feedbackLDen γ x

theorem feedbackRDen (γ : model.env []) (x : ℤ) : feedbackR.den γ x = Tree.dagger ranked () :=
  Proofs.feedbackRDen γ x

theorem pureErase : erase.Pure := .lam (.app .unit .stoup)

theorem losesName : ¬ erase.KeepsNames M := Proofs.losesName

theorem validExit : CValidLab K exit K := CValidLab.stoup K

theorem validErase : CValidLab K erase M := Proofs.validErase

theorem validSource : CValidLab (.prod K M) source M := Proofs.validSource

theorem validTarget : CValidLab (.prod K K) target K := Proofs.validTarget

theorem validFeedbackL : CValidLab K feedbackL M :=
  CValidLab.fix equivariant w1 validExit validSource

theorem validFeedbackR : CValidLab K feedbackR M := Proofs.validFeedbackR

/-- The precise square in the premise of `CEqLab.fixUnif_pool`. -/
theorem roundEq : CEqLab equality (.prod K K) roundL roundR M := Proofs.roundEq

/-- Its proposed feedback conclusion fails at an inhabited entry. -/
theorem feedbackNe : ¬ CEqLab equality K feedbackL feedbackR M := Proofs.feedbackNe

/-- All hypotheses of the typed rule except name retention, and the negation
of its conclusion. The thread model uses the original pool equality. -/
theorem counterexample :
    erase.Pure ∧ CValidLab K exit K ∧ CValidLab K erase M ∧
      CValidLab (.prod K M) source M ∧ CValidLab (.prod K K) target K ∧
      CEqLab equality (.prod K K)
        (source.ssubst (.pair (.fst .stoup) (erase.ssubst (.snd .stoup)))) (erase.ssubst target) M ∧
      ¬ CEqLab equality K (.fix exit source) (erase.ssubst (.fix exit target)) M :=
  ⟨pureErase, validExit, validErase, validSource, validTarget, roundEq, feedbackNe⟩

end SSA.LocalPoolUniformity.Labels
