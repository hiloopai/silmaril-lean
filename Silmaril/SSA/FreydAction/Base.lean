module

public import Silmaril.SSA.FreydAction.RoundTrip

/-! # Using native chosen coproducts on the value side -/

@[expose] public section

namespace SSA.FreydAction

open CategoryTheory Limits
open scoped MonoidalCategory

universe u v s w

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
  {R A B D : V}

section Choice

variable [HasFiniteCoproducts V] [DistributiveTensor V]

/-- Use the inverse of the native left distributor to select a branch. -/
noncomputable def contextCase (f : R ⊗ A ⟶ D) (g : R ⊗ B ⟶ D) : R ⊗ (A ⨿ B) ⟶ D :=
  (DistributiveTensor.leftIso R A B).inv ≫ coprod.desc f g

theorem contextCase_inl (f : R ⊗ A ⟶ D) (g : R ⊗ B ⟶ D) :
    R ◁ coprod.inl ≫ contextCase f g = f := by
  rw [← DistributiveTensor.inl_leftHom, Category.assoc]
  simp [contextCase, DistributiveTensor.leftIso]

theorem contextCase_inr (f : R ⊗ A ⟶ D) (g : R ⊗ B ⟶ D) :
    R ◁ coprod.inr ≫ contextCase f g = g := by
  rw [← DistributiveTensor.inr_leftHom, Category.assoc]
  simp [contextCase, DistributiveTensor.leftIso]

theorem contextCase_ext {f g : R ⊗ (A ⨿ B) ⟶ D}
    (hl : R ◁ coprod.inl ≫ f = R ◁ coprod.inl ≫ g)
    (hr : R ◁ coprod.inr ≫ f = R ◁ coprod.inr ≫ g) : f = g := by
  apply (cancel_epi (DistributiveTensor.leftHom R A B)).1
  exact coprod.hom_ext (by simpa using hl) (by simpa using hr)

/-- The two injections out of the initial object coincide, so the contextual
coproduct equations imply uniqueness out of its product with any parameter. -/
theorem contextZero_ext (f g : R ⊗ (⊥_ V) ⟶ D) : f = g :=
  (contextCase_inl f g).symm.trans ((congrArg (fun i => R ◁ i ≫ contextCase f g)
    (initial.hom_ext coprod.inl coprod.inr)).trans (contextCase_inr f g))

/-- A local choice only. Never override an existing `SSA.Distributive` instance. -/
@[instance_reducible] noncomputable def nativeBase : Distributive V where
  zero := ⊥_ V
  sum A B := A ⨿ B
  inl _ _ := coprod.inl
  inr _ _ := coprod.inr
  case := contextCase
  inl_case := contextCase_inl
  inr_case := contextCase_inr
  case_ext := contextCase_ext
  abort := CartesianMonoidalCategory.snd _ _ ≫ initial.to _
  abort_ext := contextZero_ext

end Choice

section Image

variable {K : Type s} [Category.{w} K] [HasFiniteCoproducts K]
  [Distributive V] (J : V ⥤ K) [PreservesFiniteCoproducts J]

/-- Compare the images of the chosen injections with the selected coproduct in K. -/
noncomputable def imageSumIso (A B : V) : J.obj (A ⊕ₒ B) ≅ J.obj A ⨿ J.obj B :=
  (imageColimit J A B).coconePointUniqueUpToIso (colimit.isColimit _)

theorem imageSumIso_inl (A B : V) :
    J.map (Distributive.inl A B) ≫ (imageSumIso J A B).hom = coprod.inl :=
  (imageColimit J A B).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) ⟨.left⟩

theorem imageSumIso_inr (A B : V) :
    J.map (Distributive.inr A B) ≫ (imageSumIso J A B).hom = coprod.inr :=
  (imageColimit J A B).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) ⟨.right⟩

theorem image_desc {X : K} (f : J.obj A ⟶ X) (g : J.obj B ⟶ X) :
    BinaryCofan.IsColimit.desc (imageColimit J A B) f g =
      (imageSumIso J A B).hom ≫ coprod.desc f g := by
  apply BinaryCofan.IsColimit.hom_ext (imageColimit J A B)
  · rw [BinaryCofan.IsColimit.inl_desc]; simp [← Category.assoc, imageSumIso_inl]
  · rw [BinaryCofan.IsColimit.inr_desc]; simp [← Category.assoc, imageSumIso_inr]

end Image

variable {C : Type s} [Category.{w} C] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [DistributiveTensor V]
  [HasFiniteCoproducts C] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J]

/-- For a native distributive Freyd model, preservation is automatic. -/
theorem distributive_iff :
    letI := nativeBase (V := V)
    (∃ F : Freyd.{w} V, Nonempty (Representation J F)) ↔ CentralTensor J := by
  let := nativeBase (V := V)
  exact (representable_iff J).trans ⟨And.left, fun h => ⟨h, inferInstance⟩⟩

end SSA.FreydAction
