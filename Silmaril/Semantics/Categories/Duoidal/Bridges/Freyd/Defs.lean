module

public import Silmaril.Semantics.Categories.Freyd.Parallel.Thms

/-! # Exact exchange for ordered Freyd parallel

The two schedules here are arrows in the same computation hom-set. Their
sources and targets use the comparisons supplied by the Freyd functor. -/

@[expose] public section

namespace CategoryTheory.FreydCategory.OrderedParallel

open scoped MonoidalCategory PremonoidalCategory

universe u v u' v'

variable {V : Type u} {C : Type v} [Category.{u'} V] [Category.{v'} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  {J : V ⥤ C} [FreydCategory J]

local notation "e" => Functor.StrongPremonoidal.tensorIso (J := J)

/-- Transport the schedule that runs the left branch first. -/
noncomputable def leftSchedule {X Y A B : V} (f : J.obj X ⟶ J.obj Y)
    (g : J.obj A ⟶ J.obj B) : J.obj (X ⊗ A) ⟶ J.obj (Y ⊗ B) :=
  (e X A).inv ≫ (f ⋉ g) ≫ (e Y B).hom

/-- Transport the schedule that runs the right branch first. -/
noncomputable def rightSchedule {X Y A B : V} (f : J.obj X ⟶ J.obj Y)
    (g : J.obj A ⟶ J.obj B) : J.obj (X ⊗ A) ⟶ J.obj (Y ⊗ B) :=
  (e X A).inv ≫ (f ⋊ g) ≫ (e Y B).hom

/-- An ordered parallel operation has exact exchange when its composition
comparison is always an equality. -/
def ExactExchange [∀ X Y : C, Preorder (X ⟶ Y)] (P : OrderedParallel J) : Prop :=
  ∀ {X Y Z A B D : V} (f : J.obj X ⟶ J.obj Y) (g : J.obj A ⟶ J.obj B)
    (h : J.obj Y ⟶ J.obj Z) (k : J.obj B ⟶ J.obj D),
    P.tensor f g ≫ P.tensor h k = P.tensor (f ≫ h) (g ≫ k)

end CategoryTheory.FreydCategory.OrderedParallel
