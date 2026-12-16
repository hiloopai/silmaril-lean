module

public import Silmaril.SSA.FreydAction.Comparison

@[expose] public section

namespace SSA.FreydAction

open CategoryTheory PremonoidalCategory
open scoped MonoidalCategory

universe u v s w t
variable {V : Type u} {C : Type s} [Category.{v} V] [Category.{w} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  {J : V ⥤ C} [FreydCategory J] {A B D : V}

namespace Proofs

open Limits

variable [Distributive V]

theorem roundTrip_eq (F : Freyd.{w} V) : roundTrip F = F := by
  refine Freyd.ext_heq rfl (HEq.rfl) (HEq.rfl) ?_ ?_
  · apply heq_of_eq
    funext R X Y f
    change F.comp (F.J (𝟙 _)) (F.comp (F.act R f) (F.J (𝟙 _))) = F.act R f
    rw [F.id_comp, F.comp_id]
  · apply heq_of_eq
    funext X Y Z f g
    apply F.copair_ext
    · exact ((roundTrip F).inl_copair f g).trans (F.inl_copair f g).symm
    · exact ((roundTrip F).inr_copair f g).trans (F.inr_copair f g).symm

variable {F : Freyd.{t} V} (E : Representation J F)

include E in
theorem centralUnit : FreydCategory.CentralUnit J := by
  apply (act_unit_iff J).1
  intro X Y f
  obtain ⟨a, rfl⟩ := (E.hom X Y).surjective f
  simpa only [E.map_comp, E.map_pure, E.map_act] using congrArg (E.hom _ _) (F.act_unit a)

include E in
theorem centralTensor : CentralTensor J := by
  constructor
  intro R S
  apply (act_assoc_iff J R S).1
  intro X Y f
  obtain ⟨a, rfl⟩ := (E.hom X Y).surjective f
  simpa only [E.map_comp, E.map_pure, E.map_act] using congrArg (E.hom _ _) (F.act_assoc R S a)

theorem map_copair [PreservesFiniteCoproducts J] (f : F.Hom A D) (g : F.Hom B D) :
    E.hom _ _ (F.copair f g) =
      BinaryCofan.IsColimit.desc (imageColimit J A B) (E.hom _ _ f) (E.hom _ _ g) := by
  apply BinaryCofan.IsColimit.hom_ext (imageColimit J A B)
  · rw [BinaryCofan.IsColimit.inl_desc]
    change J.map _ ≫ E.hom _ _ (F.copair f g) = _
    rw [← E.map_pure, ← E.map_comp, F.inl_copair]
  · rw [BinaryCofan.IsColimit.inr_desc]
    change J.map _ ≫ E.hom _ _ (F.copair f g) = _
    rw [← E.map_pure, ← E.map_comp, F.inr_copair]

theorem map_actRight (f : F.Hom A B) (R : V) :
    E.hom _ _ (SequentialFoundations.actRight F f R) = actRight J (E.hom _ _ f) R := by
  rw [actRight_eq, SequentialFoundations.actRight, E.map_comp, E.map_comp,
    E.map_act, E.map_pure, E.map_pure]

theorem representable_iff (J : V ⥤ C) [FreydCategory J] :
    (∃ F : Freyd.{w} V, Nonempty (Representation J F)) ↔
      CentralTensor J ∧ PreservesFiniteCoproducts J := by
  constructor
  · rintro ⟨F, ⟨E⟩⟩
    exact ⟨centralTensor E, E.preservesSums⟩
  · rintro ⟨ht, hs⟩
    exact ⟨ofNative J, ⟨ofNativeRepresentation J⟩⟩

end Proofs
end SSA.FreydAction
