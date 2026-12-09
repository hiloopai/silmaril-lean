module

public import Silmaril.SSA.Isotope.LetCase.Categorical.Defs

/-! # Order laws for distributive premonoidal computation categories

`FreydLaws C`: a hom preorder on `C` for which composition, left whiskering
and copairing are monotone. These are the order laws of the operations that
interpret LetCase (`bind`, `pair`, `caseWithContext`). No iteration is
involved. `LetIter.Semantics.Categorical.Ordered.Laws` adds monotone
iteration.
-/

@[expose] public section

universe u₂ v₂

namespace Silmaril.Isotope.LetCase.Semantics.Categorical.Ordered

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

/-- Hom-order laws of an ordered distributive premonoidal computation category. -/
structure FreydLaws (C : Type u₂) [Category.{v₂} C] [PremonoidalCategory C] [HasFiniteCoproducts C]
    [∀ X Y : C, Preorder (X ⟶ Y)] : Prop where
  comp_mono {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} : f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g'
  whiskerLeft_mono (X : C) {Y Z : C} {f g : Y ⟶ Z} : f ≤ g → X ◁ f ≤ X ◁ g
  desc_mono {X Y Z : C} {f f' : X ⟶ Z} {g g' : Y ⟶ Z} :
    f ≤ f' → g ≤ g' → coprod.desc f g ≤ coprod.desc f' g'

end Silmaril.Isotope.LetCase.Semantics.Categorical.Ordered
