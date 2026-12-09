module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.ValueCoproducts.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Braiding.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Distributor.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.ValueFreyd

/-! # The native Freyd functor

The inclusion `valueInclusion : Value τ Φ pe ⥤ Obj τ Φ pe` of classes with a
pure representative is a Freyd category:

- `whiskerRight_comparison`, `whiskerLeft_comparison`: on pure homs, native
  whiskering agrees with the cartesian whiskering of `Value`. Keeping the
  whiskered component holds for any arrow. Discarding it uses purity.
- `associator_comparison`, `braiding_comparison`,
  `leftUnitor_comparison`, `rightUnitor_comparison`: the native structure maps
  are the cartesian ones of `Value`. Each is checked against the projections.
  The unitors coincide syntactically.
- `valueInclusion_strongSymmetric`: `Functor.StrongSymmetricPremonoidal`, with
  identity unit and tensor comparisons. The objects are shared definitionally.
  `map_central` is `pureHoms_central`.
- `valueFreydCategory`: `FreydCategory`, since the inclusion is the identity on
  objects.
- `valueCentralUnit`: the unit comparison is the identity, hence central.
- `Value.distributiveTensor`: the cartesian tensor of `Value` distributes over
  its chosen coproducts. The native value distributor is the computation one
  (`nativeDistributor`), and its inverse `distInvTm` is pure.
- `valueDistributiveFreydCategory`: the inclusion is a distributive Freyd
  category, with finite-coproduct preservation from `ValueCoproducts`.

These instances are the structure that `LetCase.Semantics.Categorical.denote`
binds on `J`. The type and instruction models, `TypingCoherent`, and the
interpretation and reflection of derivations are separate.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory CategoryTheory.Limits CategoryTheory.FreydCategory
open scoped MonoidalCategory
open CartesianMonoidalCategory (fst snd)
open Silmaril.Isotope.LetCase.LocallyNameless (HasType Pure Refinement Tm)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

/-! ## Comparisons on morphisms -/

theorem rightTm_pure {t : Tm Empty Φ 1} (ht : Pure pe t) : Pure pe (rightTm t) :=
  .let₂ .bv (.let₁ (ht.rename _) (.pair .bv .bv))

theorem leftTm_pure {t : Tm Empty Φ 1} (ht : Pure pe t) : Pure pe (leftTm t) :=
  .let₂ .bv (.let₁ (ht.rename _) (.pair .bv .bv))

/-- **Right whiskering of a value is the cartesian one.** -/
theorem whiskerRight_comparison {X Y : Value τ Φ pe} (f : X ⟶ Y) (Z : Value τ Φ pe) :
    f.hom ▷ Z.obj = (f ▷ Z).hom := by
  obtain ⟨a, ha, hfa⟩ := f.property
  have hp : pureHoms pe (f.hom ▷ Z.obj) :=
    ⟨⟨rightTm a.1, rightTm_hasType a.2⟩, rightTm_pure pe ha, by rw [← hfa]; rfl⟩
  let g : X ⊗ Z ⟶ Y ⊗ Z := ⟨f.hom ▷ Z.obj, hp⟩
  have key : g = f ▷ Z := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.whiskerRight_fst]
      apply WideSubcategory.hom_ext
      change f.hom ▷ Z.obj ≫ (fstValue pe Y Z).hom = (fstValue pe X Z).hom ≫ f.hom
      rw [← hfa]
      exact Quotient.sound (Refinement.equiv (ValueFreydProofs.rightTm_fst pe a.2))
    · rw [CartesianMonoidalCategory.whiskerRight_snd]
      apply WideSubcategory.hom_ext
      change f.hom ▷ Z.obj ≫ (sndValue pe Y Z).hom = (sndValue pe X Z).hom
      rw [← hfa]
      exact Quotient.sound (Refinement.equiv (ValueFreydProofs.rightTm_snd pe a.2 ha))
  exact congrArg InducedWideCategory.Hom.hom key

/-- **Left whiskering of a value is the cartesian one.** -/
theorem whiskerLeft_comparison (X : Value τ Φ pe) {Y Z : Value τ Φ pe} (f : Y ⟶ Z) :
    X.obj ◁ f.hom = (X ◁ f).hom := by
  obtain ⟨a, ha, hfa⟩ := f.property
  have hp : pureHoms pe (X.obj ◁ f.hom) :=
    ⟨⟨leftTm a.1, leftTm_hasType a.2⟩, leftTm_pure pe ha, by rw [← hfa]; rfl⟩
  let g : X ⊗ Y ⟶ X ⊗ Z := ⟨X.obj ◁ f.hom, hp⟩
  have key : g = X ◁ f := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.whiskerLeft_fst]
      apply WideSubcategory.hom_ext
      change X.obj ◁ f.hom ≫ (fstValue pe X Z).hom = (fstValue pe X Y).hom
      rw [← hfa]
      exact Quotient.sound (Refinement.equiv (ValueFreydProofs.leftTm_fst pe a.2 ha))
    · rw [CartesianMonoidalCategory.whiskerLeft_snd]
      apply WideSubcategory.hom_ext
      change X.obj ◁ f.hom ≫ (sndValue pe X Z).hom = (sndValue pe X Y).hom ≫ f.hom
      rw [← hfa]
      exact Quotient.sound (Refinement.equiv (ValueFreydProofs.leftTm_snd pe a.2))
  exact congrArg InducedWideCategory.Hom.hom key

/-! ## Comparisons of structure maps -/

/-- **The native associator is the cartesian one.** -/
theorem associator_comparison (X Y Z : Value τ Φ pe) :
    (α_ X.obj Y.obj Z.obj).hom = (α_ X Y Z).hom.hom := by
  have hp : pureHoms pe (α_ X.obj Y.obj Z.obj).hom :=
    ⟨⟨assocTm, assocTm_hasType⟩, .let₂ .bv (.let₂ .bv (.pair .bv (.pair .bv .bv))), rfl⟩
  let g : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z) := ⟨(α_ X.obj Y.obj Z.obj).hom, hp⟩
  have key : g = (α_ X Y Z).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.associator_hom_fst]
      exact WideSubcategory.hom_ext _ (Quotient.sound (Refinement.equiv (ValueFreydProofs.assoc_fst pe)))
    · apply CartesianMonoidalCategory.hom_ext
      · conv_rhs => rw [Category.assoc, CartesianMonoidalCategory.associator_hom_snd_fst]
        exact WideSubcategory.hom_ext _
          (Quotient.sound (Refinement.equiv (ValueFreydProofs.assoc_snd_fst pe)))
      · conv_rhs => rw [Category.assoc, CartesianMonoidalCategory.associator_hom_snd_snd]
        exact WideSubcategory.hom_ext _
          (Quotient.sound (Refinement.equiv (ValueFreydProofs.assoc_snd_snd pe)))
  exact congrArg InducedWideCategory.Hom.hom key

/-- **The native braiding is the cartesian one.** -/
theorem braiding_comparison (X Y : Value τ Φ pe) :
    (braiding pe X.obj Y.obj).hom = (BraidedCategory.braiding X Y).hom.hom := by
  have hp : pureHoms pe (braiding pe X.obj Y.obj).hom :=
    ⟨⟨swapTm, swapTm_hasType⟩, swapTm_pure pe, rfl⟩
  let g : X ⊗ Y ⟶ Y ⊗ X := ⟨(braiding pe X.obj Y.obj).hom, hp⟩
  have key : g = (BraidedCategory.braiding X Y).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.braiding_hom_fst]
      exact WideSubcategory.hom_ext _ (Quotient.sound (Refinement.equiv (ValueFreydProofs.swap_fst pe)))
    · rw [CartesianMonoidalCategory.braiding_hom_snd]
      exact WideSubcategory.hom_ext _ (Quotient.sound (Refinement.equiv (ValueFreydProofs.swap_snd pe)))
  exact congrArg InducedWideCategory.Hom.hom key

/-- The native left unitor is the cartesian one: both are `let₂ x x₀`. -/
theorem leftUnitor_comparison (X : Value τ Φ pe) : (λ_ X.obj).hom = (λ_ X).hom.hom := rfl

/-- The native right unitor is the cartesian one: both are `let₂ x x₁`. -/
theorem rightUnitor_comparison (X : Value τ Φ pe) : (ρ_ X.obj).hom = (ρ_ X).hom.hom := rfl

/-! ## The Freyd functor -/

/-- **The inclusion is strong symmetric premonoidal**, with identity comparisons. -/
instance valueInclusion_strongSymmetric :
    Functor.StrongSymmetricPremonoidal (valueInclusion (τ := τ) (Φ := Φ) pe) where
  unitIso := Iso.refl _
  tensorIso _ _ := Iso.refl _
  tensor_naturality_left f Z :=
    (Category.comp_id _).trans ((whiskerRight_comparison pe f Z).trans (Category.id_comp _).symm)
  tensor_naturality_right X _ _ f :=
    (Category.comp_id _).trans ((whiskerLeft_comparison pe X f).trans (Category.id_comp _).symm)
  associativity X Y Z := by
    have h₁ : (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫
        𝟙 (X.obj ⊗ (Y.obj ⊗ Z.obj)) = (α_ X.obj Y.obj Z.obj).hom := by
      rw [PremonoidalCategory.whiskerLeft_id, Category.comp_id, Category.comp_id]
    have h₂ : 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 ((X.obj ⊗ Y.obj) ⊗ Z.obj) ≫
        (α_ X.obj Y.obj Z.obj).hom = (α_ X.obj Y.obj Z.obj).hom := by
      rw [PremonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp]
    exact h₁.trans (h₂.symm.trans (congrArg (fun k => 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫
      𝟙 ((X.obj ⊗ Y.obj) ⊗ Z.obj) ≫ k) (associator_comparison pe X Y Z)))
  left_unitality X := by
    have h : 𝟙 (unitObj pe) ▷ X.obj ≫ 𝟙 (unitObj pe ⊗ X.obj) ≫ (λ_ X.obj).hom =
        (λ_ X.obj).hom := by
      rw [PremonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp]
    exact h
  right_unitality X := by
    have h : X.obj ◁ 𝟙 (unitObj pe) ≫ 𝟙 (X.obj ⊗ unitObj pe) ≫ (ρ_ X.obj).hom =
        (ρ_ X.obj).hom := by
      rw [PremonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
    exact h
  map_central f := pureHoms_central pe f.property
  braiding X Y :=
    (Category.id_comp _).trans ((braiding_comparison pe X Y).symm.trans (Category.comp_id _).symm)

/-- **The native Freyd category.** -/
instance valueFreydCategory : FreydCategory (valueInclusion (τ := τ) (Φ := Φ) pe) where
  obj_bijective := ⟨fun _ _ h => WideSubcategory.ext h, fun X => ⟨⟨X⟩, rfl⟩⟩

/-- **Central unit**: the unit comparison is the identity. -/
instance valueCentralUnit : CentralUnit (valueInclusion (τ := τ) (Φ := Φ) pe) :=
  ⟨PremonoidalCategory.isCentral_id _⟩

/-! ## Distributivity of values -/

/-- A value hom whose underlying computation has a pure two-sided inverse is
invertible among values. -/
theorem isIso_of_pure_inverse {A B : Value τ Φ pe} (f : A ⟶ B) (g : B.obj ⟶ A.obj)
    (hg : pureHoms pe g) (h₁ : f.hom ≫ g = 𝟙 _) (h₂ : g ≫ f.hom = 𝟙 _) : IsIso f :=
  ⟨⟨⟨g, hg⟩, WideSubcategory.hom_ext _ h₁, WideSubcategory.hom_ext _ h₂⟩⟩

theorem descValue_comp {X Y Z W : Value τ Φ pe} (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ W) :
    descValue pe f g ≫ h = descValue pe (f ≫ h) (g ≫ h) :=
  WideSubcategory.hom_ext _ (descHom_comp pe f.hom g.hom h.hom)

/-- The native coproduct of values agrees with the chosen one. -/
noncomputable def valueCoprodIso (X Y : Value τ Φ pe) :
    (⟨coprodObj pe X.obj Y.obj⟩ : Value τ Φ pe) ≅ X ⨿ Y :=
  (valueCofanIsColimit pe X Y).coconePointUniqueUpToIso (colimit.isColimit _)

theorem valueCoprodIso_inv_eq (X Y : Value τ Φ pe) :
    (valueCoprodIso pe X Y).inv = coprod.desc (inlValue pe X Y) (inrValue pe X Y) := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc]
    exact (valueCofanIsColimit pe X Y).comp_coconePointUniqueUpToIso_inv (colimit.isColimit _)
      ⟨WalkingPair.left⟩
  · rw [coprod.inr_desc]
    exact (valueCofanIsColimit pe X Y).comp_coconePointUniqueUpToIso_inv (colimit.isColimit _)
      ⟨WalkingPair.right⟩

theorem coprod_desc_eq_value {X Y Z : Value τ Φ pe} (f : X ⟶ Z) (g : Y ⟶ Z) :
    coprod.desc f g = (valueCoprodIso pe X Y).inv ≫ descValue pe f g := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc, valueCoprodIso_inv_eq, coprod.inl_desc_assoc]
    exact ((valueCofanIsColimit pe X Y).fac (BinaryCofan.mk f g) ⟨WalkingPair.left⟩).symm
  · rw [coprod.inr_desc, valueCoprodIso_inv_eq, coprod.inr_desc_assoc]
    exact ((valueCofanIsColimit pe X Y).fac (BinaryCofan.mk f g) ⟨WalkingPair.right⟩).symm

theorem inlValue_valueCoprodIso_hom (X Y : Value τ Φ pe) :
    inlValue pe X Y ≫ (valueCoprodIso pe X Y).hom = coprod.inl := by
  rw [← coprod.inl_desc (inlValue pe X Y) (inrValue pe X Y), ← valueCoprodIso_inv_eq,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem inrValue_valueCoprodIso_hom (X Y : Value τ Φ pe) :
    inrValue pe X Y ≫ (valueCoprodIso pe X Y).hom = coprod.inr := by
  rw [← coprod.inr_desc (inlValue pe X Y) (inrValue pe X Y), ← valueCoprodIso_inv_eq,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The native value distributor, on the native value coproducts. -/
@[expose] def valueDistributor (X Y Z : Value τ Φ pe) :
    (⟨coprodObj pe (X ⊗ Y).obj (X ⊗ Z).obj⟩ : Value τ Φ pe) ⟶
      X ⊗ (⟨coprodObj pe Y.obj Z.obj⟩ : Value τ Φ pe) :=
  descValue pe (X ◁ inlValue pe Y Z) (X ◁ inrValue pe Y Z)

/-- Its computation is the native computation distributor. -/
theorem valueDistributor_hom (X Y Z : Value τ Φ pe) :
    (valueDistributor pe X Y Z).hom = (nativeDistributor pe X.obj Y.obj Z.obj).hom := by
  change descHom pe (X ◁ inlValue pe Y Z).hom (X ◁ inrValue pe Y Z).hom = _
  rw [← whiskerLeft_comparison, ← whiskerLeft_comparison]
  rfl

instance valueDistributor_isIso (X Y Z : Value τ Φ pe) : IsIso (valueDistributor pe X Y Z) :=
  isIso_of_pure_inverse pe _ (nativeDistributor pe X.obj Y.obj Z.obj).inv
    ⟨⟨distInvTm, distInvTm_hasType⟩,
      .let₂ .bv (.case .bv (.inl (.pair .bv .bv)) (.inr (.pair .bv .bv))), rfl⟩
    (by rw [valueDistributor_hom]; exact (nativeDistributor pe _ _ _).hom_inv_id)
    (by rw [valueDistributor_hom]; exact (nativeDistributor pe _ _ _).inv_hom_id)

/-- The canonical left distributor of `Value` is the native one, conjugated by
the coproduct comparisons. -/
theorem value_leftHom_eq (X Y Z : Value τ Φ pe) :
    DistributiveTensor.leftHom X Y Z =
      (valueCoprodIso pe (X ⊗ Y) (X ⊗ Z)).inv ≫ valueDistributor pe X Y Z ≫
        X ◁ (valueCoprodIso pe Y Z).hom := by
  rw [DistributiveTensor.leftHom, coprod_desc_eq_value]
  congr 1
  rw [valueDistributor, descValue_comp, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, inlValue_valueCoprodIso_hom, inrValue_valueCoprodIso_hom]

/-- **The cartesian tensor of values distributes over coproducts.** -/
instance Value.distributiveTensor : DistributiveTensor (Value τ Φ pe) where
  left_isIso X Y Z := by
    rw [value_leftHom_eq]
    infer_instance

/-- **The native distributive Freyd category.** -/
instance valueDistributiveFreydCategory :
    DistributiveFreydCategory (valueInclusion (τ := τ) (Φ := Φ) pe) where
  toFreydCategory := valueFreydCategory pe

end Silmaril.Isotope.LetCase.Syntactic
