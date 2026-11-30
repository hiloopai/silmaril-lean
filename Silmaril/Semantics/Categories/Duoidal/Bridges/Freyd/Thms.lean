module

public import Silmaril.Semantics.Categories.Duoidal.Bridges.Freyd.Defs
import Silmaril.Proofs.Semantics.Categories.Duoidal.Bridges.Freyd.Laws

/-! # Comparing lax and exact Freyd exchange

The inequalities compare computation arrows on interpreted value objects.
Their categorical input is a single premonoidal tensor with Freyd comparison
maps. Duoidal interchange would require two monoidal structures and a
separate object-indexed morphism with its own naturality and coherence. -/

public section

namespace CategoryTheory.FreydCategory.OrderedParallel

open scoped MonoidalCategory PremonoidalCategory

universe u v u' v'

variable {V : Type u} {C : Type v} [Category.{u'} V] [Category.{v'} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [∀ X Y : C, Preorder (X ⟶ Y)]
  {J : V ⥤ C} [FreydCategory J]

/-- Lax exchange places both sequential schedules below the parallel arrow. -/
theorem schedules_le (P : OrderedParallel J) {X Y A B : V}
    (f : J.obj X ⟶ J.obj Y) (g : J.obj A ⟶ J.obj B) :
    leftSchedule f g ≤ P.tensor f g ∧ rightSchedule f g ≤ P.tensor f g :=
  Proofs.schedules_le P f g

/-- An ordered parallel operation preserves composition exactly if and only if
it agrees with both sequential schedules on every pair of arrows. -/
theorem exact_iff_schedules {P : OrderedParallel J} :
    ExactExchange P ↔
      ∀ {X Y A B : V} (f : J.obj X ⟶ J.obj Y) (g : J.obj A ⟶ J.obj B),
        leftSchedule f g = P.tensor f g ∧ rightSchedule f g = P.tensor f g :=
  Proofs.exact_iff_schedules

/-- When the computation tensor is bifunctorial, agreement with one schedule
suffices. A symmetric monoidal computation tensor sharing the premonoidal
tensor data supplies `interchange` by its tensor composition law. -/
theorem exact_of_bifunctorial {P : OrderedParallel J}
    (interchange : ∀ {X Y Z A B D : C} (f : X ⟶ Y) (h : Y ⟶ Z)
      (g : A ⟶ B) (k : B ⟶ D), (f ⊗ₘ g) ≫ (h ⊗ₘ k) = (f ≫ h) ⊗ₘ (g ≫ k))
    (tight : ∀ {X Y A B : V} (f : J.obj X ⟶ J.obj Y) (g : J.obj A ⟶ J.obj B),
      leftSchedule f g = P.tensor f g) : ExactExchange P :=
  Proofs.exact_of_bifunctorial interchange tight

end CategoryTheory.FreydCategory.OrderedParallel
