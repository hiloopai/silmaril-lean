module

public import Silmaril.Calculi.SSABridge.Syntax.Thms
import Silmaril.Proofs.Calculi.SSABridge.Image

/-! # The image of Neel Krishnaswami's two typing judgments -/

public section

namespace Silmaril.Calculi.SSABridge

open Isotope.LetIter.LocallyNameless

variable {S : SSA.Sig} {Γ : SSA.Ctx S} {A : S.Ty} {ε : SSA.Eff}

/-- At the upper effect, the image consists of *all* exactly typed positional terms. -/
theorem toIter_image (t : Tm Empty (Op S) Γ.length) :
    (∃ a : SSA.Tm S .imp Γ A, toIter a = t) ↔ HasType (Op S) .nil (context Γ) t (typeCode A) :=
  Proofs.toIter_image t

/-- Native purity recovers a pure derivation whose subsumption is the original term. -/
theorem pure_of_toIter (a : SSA.Tm S ε Γ A) (h : Pure false (toIter a)) :
    ∃ v : SSA.Tm S .pure Γ A, v.up = a :=
  Proofs.pure_of_toIter a h

/-- At the lower effect, add precisely native syntactic purity. -/
theorem toIter_image_pure (t : Tm Empty (Op S) Γ.length) :
    (∃ a : SSA.Tm S .pure Γ A, toIter a = t) ↔
      HasType (Op S) .nil (context Γ) t (typeCode A) ∧ Pure false t :=
  Proofs.toIter_image_pure t

end Silmaril.Calculi.SSABridge
