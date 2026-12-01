module

public import Silmaril.Semantics.Categories.Freyd.ObjectLift.Defs

public section

namespace Silmaril.Proofs.Semantics.Categories.Freyd.ObjectLift

open CategoryTheory CategoryTheory.Limits CategoryTheory.FreydCategory.ObjectLift
open scoped MonoidalCategory

universe u v w

set_option backward.isDefEq.respectTransparency false

attribute [local instance] uliftCategory finiteCoproducts

variable {D : Type u} [Category.{v} D] [HasFiniteCoproducts D]

local notation "↓" => (ULift.downFunctor : ULift D ⥤ D)

@[reassoc (attr := simp)]
private theorem inl_compare (X Y : ULift.{w} D) :
    coprod.inl ≫ (coprodIso X Y).hom = ↓.map (coprod.inl : X ⟶ X ⨿ Y) :=
  inl_coprodComparison ↓ X Y

@[reassoc (attr := simp)]
private theorem inr_compare (X Y : ULift.{w} D) :
    coprod.inr ≫ (coprodIso X Y).hom = ↓.map (coprod.inr : Y ⟶ X ⨿ Y) :=
  inr_coprodComparison ↓ X Y

@[reassoc (attr := simp)]
private theorem map_inl_compare_inv (X Y : ULift.{w} D) :
    ↓.map (coprod.inl : X ⟶ X ⨿ Y) ≫ (coprodIso X Y).inv = coprod.inl := by
  rw [← inl_compare, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

@[reassoc (attr := simp)]
private theorem map_inr_compare_inv (X Y : ULift.{w} D) :
    ↓.map (coprod.inr : Y ⟶ X ⨿ Y) ≫ (coprodIso X Y).inv = coprod.inr := by
  rw [← inr_compare, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

section Distribution

attribute [local instance] tensor
variable [MonoidalCategoryStruct D]

/-- The conjugation relating the two canonical distributors. -/
private theorem compare_distribution
    (comp : ∀ (X : D) {A B E : D} (f : A ⟶ B) (g : B ⟶ E),
      X ◁ (f ≫ g) = X ◁ f ≫ X ◁ g)
    (X Y Z : ULift.{w} D) :
    (coprodIso (X ⊗ Y) (X ⊗ Z)).hom ≫ ↓.map (DistributiveTensor.leftHom X Y Z) =
      DistributiveTensor.leftHom X.down Y.down Z.down ≫ X.down ◁ (coprodIso Y Z).hom := by
  apply coprod.hom_ext
  · rw [inl_compare_assoc, ← Functor.map_comp, DistributiveTensor.inl_leftHom,
      DistributiveTensor.inl_leftHom_assoc, ← comp, inl_compare]
    rfl
  · rw [inr_compare_assoc, ← Functor.map_comp, DistributiveTensor.inr_leftHom,
      DistributiveTensor.inr_leftHom_assoc, ← comp, inr_compare]
    rfl

theorem distributive [DistributiveTensor D]
    (ident : ∀ X Y : D, X ◁ 𝟙 Y = 𝟙 (X ⊗ Y))
    (comp : ∀ (X : D) {A B E : D} (f : A ⟶ B) (g : B ⟶ E),
      X ◁ (f ≫ g) = X ◁ f ≫ X ◁ g) :
    DistributiveTensor (ULift.{w} D) where
  left_isIso X Y Z := by
    let : (↓).IsEquivalence := Equivalence.isEquivalence_inverse ULift.equivalence
    let e := coprodIso (X ⊗ Y) (X ⊗ Z)
    let d := coprodIso Y Z
    have : IsIso (X.down ◁ d.hom) :=
      (show X.down ⊗ (Y.down ⨿ Z.down) ≅ X.down ⊗ (Y ⨿ Z).down from
        { hom := X.down ◁ d.hom
          inv := X.down ◁ d.inv
          hom_inv_id := by rw [← comp, d.hom_inv_id, ident]
          inv_hom_id := by rw [← comp, d.inv_hom_id, ident] }).isIso_hom
    have : IsIso (↓.map (DistributiveTensor.leftHom X Y Z)) := by
      rw [e.eq_inv_comp.mpr (compare_distribution comp X Y Z)]
      infer_instance
    exact isIso_of_reflects_iso _ (↓)

end Distribution

section Iteration

private theorem compare_desc {X Y Z : ULift.{w} D} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (coprodIso X Y).hom ≫ ↓.map (coprod.desc f g) = coprod.desc (↓.map f) (↓.map g) := by
  apply coprod.hom_ext
  · rw [inl_compare_assoc, ← Functor.map_comp, coprod.inl_desc, coprod.inl_desc]
  · rw [inr_compare_assoc, ← Functor.map_comp, coprod.inr_desc, coprod.inr_desc]

private theorem compare_map {X Y X' Y' : ULift.{w} D} (f : X ⟶ X') (g : Y ⟶ Y') :
    ↓.map (coprod.map f g) ≫ (coprodIso X' Y').inv =
      (coprodIso X Y).inv ≫ coprod.map (↓.map f) (↓.map g) := by
  apply (coprodIso X Y).eq_inv_comp.mpr
  rw [← Category.assoc]
  exact (coprodIso X' Y').comp_inv_eq.mpr (coprodComparison_natural ↓ f g)

variable [Iteration D] [ElgotCategory D]
attribute [local instance] iteration

theorem elgot : ElgotCategory (ULift.{w} D) where
  fixpoint {X Y} f := by
    let f₀ := ↓.map f ≫ (coprodIso Y X).inv
    change iterate f₀ = ↓.map f ≫ ↓.map (coprod.desc (𝟙 Y) (iterate f))
    rw [ElgotCategory.fixpoint f₀]
    have h := (coprodIso Y X).eq_inv_comp.mpr
      (compare_desc (𝟙 Y) (iterate f))
    change ↓.map (coprod.desc (𝟙 Y) (iterate f)) =
      (coprodIso Y X).inv ≫ coprod.desc (𝟙 Y.down) (iterate f₀) at h
    rw [h, Category.assoc]
    rfl
  naturality {X Y Z} f g := by
    change iterate (↓.map f ≫ (coprodIso Y X).inv) ≫ ↓.map g =
      iterate (↓.map (f ≫ coprod.map g (𝟙 X)) ≫ (coprodIso Z X).inv)
    rw [ElgotCategory.naturality, Functor.map_comp]
    simp only [Category.assoc, compare_map]
    rfl
  codiagonal {X Y} f := by
    let e := coprodIso Y X
    let f₀ := ↓.map f ≫ (coprodIso (Y ⨿ X) X).inv
    change iterate (iterate f₀ ≫ e.inv) = iterate
      (↓.map (f ≫ coprod.desc (𝟙 (Y ⨿ X)) (coprod.inr : X ⟶ Y ⨿ X)) ≫ e.inv)
    rw [ElgotCategory.naturality, ElgotCategory.codiagonal, Functor.map_comp]
    apply congrArg (fun h : X.down ⟶ Y.down ⨿ X.down => iterate h)
    simp only [f₀, Category.assoc]
    apply congrArg (fun h : ((Y ⨿ X) ⨿ X).down ⟶ Y.down ⨿ X.down => ↓.map f ≫ h)
    symm
    apply (coprodIso (Y ⨿ X) X).eq_inv_comp.mpr
    rw [← Category.assoc, compare_desc]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, ← Category.assoc, coprod.inl_map,
        Category.assoc, coprod.inl_desc]
      change 𝟙 (Y ⨿ X).down ≫ e.inv = e.inv ≫ 𝟙 (Y.down ⨿ X.down)
      rw [Category.id_comp, Category.comp_id]
    · rw [coprod.inr_desc_assoc, map_inr_compare_inv, ← Category.assoc, coprod.inr_map,
        Category.assoc, coprod.inr_desc]
      change (coprod.inr : X.down ⟶ Y.down ⨿ X.down) = 𝟙 X.down ≫ coprod.inr
      rw [Category.id_comp]

end Iteration

section Strength

attribute [local instance] premonoidal iteration
variable [PremonoidalCategory D] [DistributivePremonoidalCategory D]
  [DistributivePremonoidalCategory (ULift.{w} D)]

private theorem compare_distribution_inv (Z Y X : ULift.{w} D) :
    ↓.map (DistributivePremonoidalCategory.leftInv Z Y X) ≫ (coprodIso (Z ⊗ Y) (Z ⊗ X)).inv =
      Z.down ◁ (coprodIso Y X).inv ≫ DistributivePremonoidalCategory.leftInv Z.down Y.down X.down := by
  let e := coprodIso (Z ⊗ Y) (Z ⊗ X)
  let d := coprodIso Y X
  let m := ↓.mapIso (DistributiveTensor.leftIso Z Y X)
  let n := DistributiveTensor.leftIso Z.down Y.down X.down
  let k := PremonoidalCategory.whiskerLeftIso Z.down d
  change m.inv ≫ e.inv = k.inv ≫ n.inv
  have eq : e.hom ≫ m.hom = n.hom ≫ k.hom :=
    compare_distribution PremonoidalCategory.whiskerLeft_comp Z Y X
  exact congrArg Iso.inv (Iso.ext eq : e ≪≫ m = n ≪≫ k)

variable [Iteration D]

theorem iterate_whiskerLeft
    (strength : ∀ (Z : D) {X Y : D} (f : X ⟶ Y ⨿ X),
      iterate ((Z ◁ f) ≫ DistributivePremonoidalCategory.leftInv Z Y X) = Z ◁ iterate f)
    (Z : ULift.{w} D) {X Y : ULift.{w} D} (f : X ⟶ Y ⨿ X) :
    iterate ((Z ◁ f) ≫ DistributivePremonoidalCategory.leftInv Z Y X) = Z ◁ iterate f := by
  change iterate ((Z.down ◁ ↓.map f ≫ ↓.map (DistributivePremonoidalCategory.leftInv Z Y X)) ≫
    (coprodIso (Z ⊗ Y) (Z ⊗ X)).inv) = Z.down ◁ iterate (↓.map f ≫ (coprodIso Y X).inv)
  rw [Category.assoc, compare_distribution_inv, ← Category.assoc,
    ← PremonoidalCategory.whiskerLeft_comp]
  exact strength Z.down (X := X.down) (Y := Y.down) (↓.map f ≫ (coprodIso Y X).inv)

end Strength

section Uniformity

attribute [local instance] iteration
variable {V : Type*} [Category V] (J : V ⥤ D) [Iteration D]

theorem uniformity
    (uniform : ∀ {A E : V} {B : D} (f : J.obj A ⟶ B ⨿ J.obj A)
      (g : J.obj E ⟶ B ⨿ J.obj E) (h : A ⟶ E),
      f ≫ coprod.map (𝟙 B) (J.map h) = J.map h ≫ g → iterate f = J.map h ≫ iterate g)
    {A E : ULift.{w} V} {B : ULift.{w} D}
    (f : (functor J).obj A ⟶ B ⨿ (functor J).obj A)
    (g : (functor J).obj E ⟶ B ⨿ (functor J).obj E) (h : A ⟶ E)
    (comm : f ≫ coprod.map (𝟙 B) ((functor J).map h) = (functor J).map h ≫ g) :
    iterate f = (functor J).map h ≫ iterate g := by
  let e := coprodIso B ((functor J).obj A)
  let d := coprodIso B ((functor J).obj E)
  change iterate (↓.map f ≫ e.inv) =
    J.map (X := A.down) (Y := E.down) h ≫ iterate (↓.map g ≫ d.inv)
  apply uniform (B := B.down)
  have eq := congrArg (fun k : (functor J).obj A ⟶ B ⨿ (functor J).obj E =>
    ↓.map k ≫ d.inv) comm
  simp only [Functor.map_comp, Category.assoc, d, compare_map] at eq
  rw [Category.assoc]
  exact eq

end Uniformity

end Silmaril.Proofs.Semantics.Categories.Freyd.ObjectLift
