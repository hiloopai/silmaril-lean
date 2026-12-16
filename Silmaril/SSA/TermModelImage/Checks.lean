module

import Silmaril.SSA.TermModelImage.Thms

/-! # Public clients of the two term-model comparisons for Neel Krishnaswami's SSA -/

open CategoryTheory MonoidalCategory SSA SSA.TermModelImage
open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

example : InImage SequentialFoundations.inconsistent ∧ ¬ InImage tickSig :=
  ⟨inconsistent_inImage, tick_not_inImage⟩

example (n : Nat) : ticks n ≠ ticks (n + 1) :=
  fun h => Nat.ne_of_lt (Nat.lt_succ_self n) (ticks_injective h)

-- Even the hom-set comparison for an ordinary monad is impossible at unit.
example (T : CategoryTheory.Monad (Syn tickSig)) :
    ¬ Nonempty ((𝟙_ (Syn tickSig) ⟶ T.obj (𝟙_ (Syn tickSig))) ≃
      (Syn.K tickSig).Hom (𝟙_ (Syn tickSig)) (𝟙_ (Syn tickSig))) :=
  fun ⟨e⟩ => tick_no_encoding _ e.symm e.symm.injective

-- The positive case supplies an actual monad model and a model isomorphism.
example (S : Sig) (z : Tm S .pure [] .zero) :
    ∃ J : Monadic (Syn S) S, Nonempty ((embed (Syn S) S).obj J ≅ model S) :=
  inImage_of_unit_to_zero z.wk
