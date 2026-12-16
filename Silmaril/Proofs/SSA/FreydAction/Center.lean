module

public import Silmaril.SSA.FreydAction.RoundTrip

@[expose] public section

namespace SSA.FreydAction

open CategoryTheory PremonoidalCategory
open scoped MonoidalCategory

universe u v s w t
variable {V : Type u} {C : Type s} [Category.{v} V] [Category.{w} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  {J : V ⥤ C} [FreydCategory J]

open SequentialFoundations (Computation)

namespace Proofs

variable [Distributive V] {F : Freyd.{t} V} (E : Representation J F)
  {X Y Z W : Computation F}

theorem leftTensor_map (f : X ⟶ Y) (g : Z ⟶ W) :
    leftTensor (E.functor.map f) (E.functor.map g) ≫ (E.tensorIso Y W).hom =
      (E.tensorIso X Z).hom ≫ E.functor.map (leftTensor f g) := by
  simp only [leftTensor, Category.assoc, Functor.map_comp,
    E.tensor_naturality_right, E.tensor_naturality_left_assoc]

theorem rightTensor_map (f : X ⟶ Y) (g : Z ⟶ W) :
    rightTensor (E.functor.map f) (E.functor.map g) ≫ (E.tensorIso Y W).hom =
      (E.tensorIso X Z).hom ≫ E.functor.map (rightTensor f g) := by
  simp only [rightTensor, Category.assoc, Functor.map_comp,
    E.tensor_naturality_left, E.tensor_naturality_right_assoc]

theorem exchange_iff (f : X ⟶ Y) (g : Z ⟶ W) :
    leftTensor (E.functor.map f) (E.functor.map g) = rightTensor (E.functor.map f) (E.functor.map g) ↔
      leftTensor f g = rightTensor f g := by
  rw [← cancel_mono (E.tensorIso Y W).hom, leftTensor_map, rightTensor_map,
    cancel_epi (E.tensorIso X Z).hom]
  exact E.functor.map_injective.eq_iff

theorem central_iff (f : X ⟶ Y) : IsCentral (E.functor.map f) ↔ IsCentral f := by
  constructor
  · intro h
    exact ⟨fun g => (exchange_iff E f g).1 (h.1 _), fun g => (exchange_iff E g f).1 (h.2 _)⟩
  · intro h
    constructor <;> intro A B g
    all_goals
      obtain ⟨X', rfl⟩ := E.obj_bijective.2 A
      obtain ⟨Y', rfl⟩ := E.obj_bijective.2 B
      obtain ⟨g', rfl⟩ := E.functor.map_surjective g
    · exact (exchange_iff E f g').2 (h.1 _)
    · exact (exchange_iff E g' f).2 (h.2 _)

end Proofs
end SSA.FreydAction
