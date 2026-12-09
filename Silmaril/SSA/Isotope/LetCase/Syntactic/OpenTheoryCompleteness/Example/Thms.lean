module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheoryCompleteness.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheory.Example.Thms

/-! # Regression: an open coin theory in all its lawful models

Over the free name `x : unit` and a bound `y : unit`, take the open theory
`openFlip` with the single instance `inl x ⊑ flip x`, which mentions the free
name. Every lawful model of `openFlip` itself satisfies
`let z = y in inl x ≤ let z = y in flip x`, the instance under a binder.
This goes through refinement over the packed closure and its iff.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenTheoryCompletenessExample

open Silmaril.Isotope.LetCase.LocallyNameless (Refinement HasType)
open LetIter.Semantics.Categorical.Ordered.SetModel (Coin)
open OpenExample (Γx βy nameResolved_Γx)
open OpenTheoryExample (openFlip)

local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit

theorem openFlip_modelValid :
    OpenTheoryModelValid false Γx openFlip βy (.let₁ (.bv 0) (.inl (.fv "x")))
      (.let₁ (.bv 0) (.op .flip (.fv "x"))) C2 :=
  have ha : HasType Coin Γx βy (.let₁ (.bv 0) (.inl (.fv "x"))) C2 := .let₁ .bv (.inl (.fv rfl))
  have hb : HasType Coin Γx βy (.let₁ (.bv 0) (.op .flip (.fv "x"))) C2 := .let₁ .bv (.op (.fv rfl))
  (packed_refinement_iff_modelValid false nameResolved_Γx ha hb).1
    (refinement_packed false nameResolved_Γx
      (.let₁ (Refinement.refl .bv)
        (.primitive (Or.inl ⟨rfl, rfl, rfl⟩) (.inl (.fv rfl)) (.op (.fv rfl)))))

end Silmaril.Isotope.LetCase.Syntactic.OpenTheoryCompletenessExample
