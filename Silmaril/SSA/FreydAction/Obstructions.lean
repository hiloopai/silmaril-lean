module

public import Silmaril.SSA.FreydAction.Base
import Silmaril.Proofs.SSA.FreydAction.Obstructions

/-! # Why the chosen comparisons matter -/

public section

namespace SSA.FreydAction

open CategoryTheory Limits
open scoped MonoidalCategory

/-- The unrestricted converse fails even with native distributivity and preserved sums. -/
theorem not_all_distributive_representable :
    ¬ (∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
      [CartesianMonoidalCategory V] [SymmetricCategory V]
      [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
      [HasFiniteCoproducts V] [HasFiniteCoproducts C]
      [DistributiveTensor V] [DistributivePremonoidalCategory C]
      (J : V ⥤ C) [DistributiveFreydCategory J],
      letI := nativeBase (V := V)
      ∃ F : Freyd.{0} V, Nonempty (Representation J F)) :=
  Proofs.not_all_distributive_representable

/-- Over plain Freyd categories, centrality of the unit alone does not ensure associativity. -/
theorem not_all_centralUnit_associative :
    ¬ (∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
      [CartesianMonoidalCategory V] [SymmetricCategory V]
      [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
      (J : V ⥤ C) [FreydCategory J] [FreydCategory.CentralUnit J]
      (R : V) {A B : V} (f : J.obj A ⟶ J.obj B),
      act J (R ⊗ R) f ≫ J.map (α_ R R B).hom = J.map (α_ R R A).hom ≫ act J R (act J R f)) :=
  Proofs.not_all_centralUnit_associative

end SSA.FreydAction
