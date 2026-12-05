module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Thms

/-! # Ordered strong Elgot Freyd models

`Laws C`: the hom-order laws on the computation category `C` that refinement
soundness for LetIter needs, with each law's source kept separate:

- `comp_mono`: composition is monotone in both arguments. This is the bare
  hom-order enrichment, the hypothesis form already used by
  `LetParIter.Refinement` and by `RegionIter.denoteRegion_le_iff` (#7827).
- `whiskerLeft_mono`: left whiskering `X ◁ -` is monotone. This is a
  premonoidal law (the left half of `Refinement.Models.OrderedPremonoidal`);
  it does not follow from `comp_mono`.
- `desc_mono`: copairing `coprod.desc` is monotone. This is a coproduct law;
  `comp_mono` alone does not make the injections jointly order-reflecting.
- `iterate_mono`: categorical iteration is monotone in its body. This is an
  iteration law, independent of the others.

Monotonicity of the context-retaining combinators (`extend`, `bind`, `pair`,
`caseWithContext`, `retainLeft`, `contextualLoop`) is derived from these four
laws; it is not assumed.
-/

@[expose] public section

universe v₂ u₂

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

/-- Hom-order laws of an ordered strong Elgot Freyd computation category. -/
structure Laws (C : Type u₂) [Category.{v₂} C] [PremonoidalCategory C] [HasFiniteCoproducts C]
    [Iteration C] [∀ X Y : C, Preorder (X ⟶ Y)] : Prop where
  comp_mono {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} : f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g'
  whiskerLeft_mono (X : C) {Y Z : C} {f g : Y ⟶ Z} : f ≤ g → X ◁ f ≤ X ◁ g
  desc_mono {X Y Z : C} {f f' : X ⟶ Z} {g g' : Y ⟶ Z} :
    f ≤ f' → g ≤ g' → coprod.desc f g ≤ coprod.desc f' g'
  iterate_mono {X Y : C} {f g : X ⟶ Y ⨿ X} : f ≤ g → iterate f ≤ iterate g

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered
