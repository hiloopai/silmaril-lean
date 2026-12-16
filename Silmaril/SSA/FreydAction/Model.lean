module

public import Silmaril.SSA.FreydAction.Coherence
public import Silmaril.SSA.Krishnaswami.Cat.FreydEquiv.Thms

/-! # The inverse construction over Krishnaswami's chosen distributive base -/

@[expose] public section

namespace SSA.FreydAction

open CategoryTheory PremonoidalCategory
open scoped MonoidalCategory

universe u v s w t
variable {V : Type u} {C : Type s} [Category.{v} V] [Category.{w} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  (J : V ⥤ C) [FreydCategory J]

open Limits
open SequentialFoundations (includePure)

variable [Distributive V]

section Sums

variable [PreservesFiniteCoproducts J]

/-- Use the images of the *chosen* value injections. We never equate
their codomain with a globally chosen coproduct in C. -/
noncomputable def imageColimit (A B : V) :
    IsColimit (BinaryCofan.mk (J.map (Distributive.inl A B)) (J.map (Distributive.inr A B))) :=
  isColimitMapCoconeBinaryCofanEquiv J _ _
    (isColimitOfPreserves J (SequentialFoundations.valueColimit A B))

noncomputable def imageInitial : IsInitial (J.obj (𝟘_ V)) :=
  isColimitMapCoconeEmptyCoconeEquiv J _ (isColimitOfPreserves J SequentialFoundations.valueInitial)

end Sums

/-- Every arrow between the two images is a computation. Pure inclusion may
identify arrows. The chosen comparisons need not be identities. -/
noncomputable def ofNative [CentralTensor J] [PreservesFiniteCoproducts J] : Freyd.{w} V where
  Hom X Y := J.obj X ⟶ J.obj Y
  comp f g := f ≫ g
  J := J.map
  act R {_ _} f := act J R f
  copair := BinaryCofan.IsColimit.desc (imageColimit J _ _)
  id_comp f := by rw [J.map_id, Category.id_comp]
  comp_id f := by rw [J.map_id, Category.comp_id]
  assoc := Category.assoc
  J_comp := J.map_comp
  act_comp R {_ _ _} f g := act_comp J R f g
  act_J R {_ _} f := act_map J R f
  act_natural := act_natural J
  act_unit := (act_unit_iff J).2 (centralUnit_of_tensor J)
  act_assoc R S := (act_assoc_iff J R S).2 (CentralTensor.central R S)
  inl_copair := BinaryCofan.IsColimit.inl_desc (imageColimit J _ _)
  inr_copair := BinaryCofan.IsColimit.inr_desc (imageColimit J _ _)
  copair_ext := BinaryCofan.IsColimit.hom_ext (imageColimit J _ _)
  zero_ext := (imageInitial J).hom_ext

/-- A model comparison over V. The inverse on every hom is required.
Preservation of copairing will follow from the pure injections. -/
structure Representation (F : Freyd.{t} V) where
  hom (A B : V) : F.Hom A B ≃ (J.obj A ⟶ J.obj B)
  map_comp {A B D : V} (f : F.Hom A B) (g : F.Hom B D) :
    hom _ _ (F.comp f g) = hom _ _ f ≫ hom _ _ g
  map_pure {A B : V} (g : A ⟶ B) : hom _ _ (F.J g) = J.map g
  map_act (R : V) {A B : V} (f : F.Hom A B) : hom _ _ (F.act R f) = act J R (hom _ _ f)

/-- The native round trip retains the arrows literally. -/
noncomputable def ofNativeRepresentation [CentralTensor J] [PreservesFiniteCoproducts J] :
    Representation J (ofNative J) where
  hom _ _ := Equiv.refl _
  map_comp _ _ := rfl
  map_pure _ := rfl
  map_act _ {_ _} _ := rfl

/-- The forward construction has identity comparisons. -/
instance (F : Freyd.{w} V) : CentralTensor (includePure F) :=
  ⟨fun _ _ => isCentral_id _⟩

/-- Choose the existing preservation proof locally. -/
noncomputable def roundTrip (F : Freyd.{w} V) : Freyd.{w} V :=
  letI := SequentialFoundations.preservesSums F
  ofNative (includePure F)

end SSA.FreydAction
