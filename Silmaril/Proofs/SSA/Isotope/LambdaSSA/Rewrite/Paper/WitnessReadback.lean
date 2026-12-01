module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenGeneratedReadback
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Values.Product.Shuffle.Interchange.Thms

/-! # Per-witness readback through unary and binary let in a chosen model -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadback

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback (RegionReadback)
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)

set_option hygiene false in
local notation "S" => p.Eqv
set_option hygiene false in
local notation "Val" => ValueCategory p
set_option hygiene false in
local notation "inc" => inclusion p
set_option hygiene false in
local notation "M" => typeModel p

attribute [local instance] valueCartesian valueHasFiniteCoproducts valueBraided
local instance : Fact (StructuralValues.IncludesUnitEta S) := ⟨p.includesUnitEta⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

set_option backward.isDefEq.respectTransparency false

local instance : HasEff Φ Bool := noInstructions

/-- The chosen Cartesian pairing is the syntax pairing. -/
theorem inc_map_lift {X Y Z : Val} (f : X ⟶ Y) (g : X ⟶ Z) :
    (inc).map (CartesianMonoidalCategory.lift f g) = pairArrows S ((inc).map f) ((inc).map g) := by
  let v := CartesianMonoidalCategory.lift f g
  have hv : ProjectedCopyingReturn S false v.1 := v.2.1
  have hd : ProjectedCopyingReturn S false (pairArrows S f.1 g.1) := by
    refine ⟨projectedPureReturn_pairArrows S false f.2.1.1 g.2.1.1, ?_⟩
    obtain ⟨f₀, cf, ef⟩ := f.2.1.2
    obtain ⟨g₀, cg, eg⟩ := g.2.1.2
    exact ⟨Paper.TypeCategory.pairArrows (X := (show τ from X.obj.as)) (A := (show τ from Y.obj.as))
      (B := (show τ from Z.obj.as)) f₀ g₀, Paper.TypeCategory.centralCopies_pair cf cg,
      by rw [map_pairArrows, ef, eg]⟩
  have vf : v.1 ≫ productFst S (show τ from Y.obj.as) (show τ from Z.obj.as) = f.1 :=
    congrArg (·.1) (CartesianMonoidalCategory.lift_fst f g)
  have vs : v.1 ≫ productSnd S (show τ from Y.obj.as) (show τ from Z.obj.as) = g.1 :=
    congrArg (·.1) (CartesianMonoidalCategory.lift_snd f g)
  exact projections_ext S false hv hd
    (vf.trans (pairing_fst_of_discard S f.1 g.1 g.2.2).symm)
    (vs.trans (pairing_snd_of_discard S f.1 g.1 f.2.2).symm)

theorem inc_map_associator_hom (X Y Z : Val) :
    (inc).map (α_ X Y Z).hom = (projection S).map (Paper.TypeCategory.associate (Φ := Φ) (show τ from X.obj.as) (show τ from Y.obj.as) (show τ from Z.obj.as)) := by
  rw [Paper.TypeCategory.associate_eq_pair, map_pairArrows, map_pairArrows]
  simp only [CategoryTheory.Functor.map_comp]
  have h : (α_ X Y Z).hom = CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _)
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _)
        (CartesianMonoidalCategory.snd _ _)) := by
    ext <;> simp
  rw [h, inc_map_lift, inc_map_lift]
  simp only [CategoryTheory.Functor.map_comp]
  rfl

theorem inc_map_associator_inv (X Y Z : Val) :
    (inc).map (α_ X Y Z).inv =
      (projection S).map (Paper.TypeCategory.unassociate (Φ := Φ) (show τ from X.obj.as) (show τ from Y.obj.as) (show τ from Z.obj.as)) := by
  have h1 : (inc).map (α_ X Y Z).hom ≫ (projection S).map (Paper.TypeCategory.unassociate (Φ := Φ) (show τ from X.obj.as) (show τ from Y.obj.as) (show τ from Z.obj.as)) = 𝟙 _ := by
    rw [inc_map_associator_hom, ← CategoryTheory.Functor.map_comp, Paper.TypeCategory.associate_unassociate, CategoryTheory.Functor.map_id]; rfl
  calc (inc).map (α_ X Y Z).inv = (inc).map (α_ X Y Z).inv ≫ ((inc).map (α_ X Y Z).hom ≫ (projection S).map (Paper.TypeCategory.unassociate (Φ := Φ) (show τ from X.obj.as) (show τ from Y.obj.as) (show τ from Z.obj.as))) := by rw [h1, Category.comp_id]
    _ = _ := by rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

variable (d : DistributorReturns p)

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (extend bind) in
theorem extend_eq {X : Val} {A : τ} (fa : (inc).obj X ⟶ (inc).obj ((M).obj A)) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    extend (inc) fa = diagonalArrow S ((inc).obj X) ≫ (whiskerLeftFunctor S ((inc).obj X)).map fa := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  obtain ⟨h, eq⟩ := sharedTensor p d X X
  obtain ⟨h', eq'⟩ := sharedTensor p d X ((M).obj A)
  simp only [extend, eq, eq',
    eqToIso_refl, Iso.refl_inv, Iso.refl_hom,
    Category.id_comp, Category.comp_id, PremonoidalCategory.leftTensor,
    PremonoidalCategory.id_whiskerRight]
  have hd := Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenGeneratedReadback.inclusion_map_diagonal p (show τ from X.obj.as)
  erw [hd, Category.id_comp]
  rfl

theorem inl_coprodIso_inv (A B : τ) :
    (inc).map (coprod.inl ≫ ((M).coprodIso A B).inv) = (sumCofan S A B).inl := by
  have h := (Paper.Extension.Singleton.ValueCoproducts.valueSumIsColimit S false (copairPure p) A B).comp_coconePointUniqueUpToIso_inv
    (colimit.isColimit _) ⟨WalkingPair.left⟩
  exact congrArg (inc).map h

theorem packLabel_untag (A : τ) :
    (inc).map (labelInject (M) 0 (show At [A] 0 A from rfl) ≫ packLabel (M) [A]) ≫
      WithInstructionFreeDestructure.LetComposition.untag p A = 𝟙 _ := by
  rw [labelInject_packLabel]
  simp only [packedLabelInject, eqToHom_refl, Category.id_comp]
  rw [inl_coprodIso_inv]
  exact (sumCofanIsColimit S A _).fac _ ⟨WalkingPair.left⟩

theorem transport {X Y : Val} (e : X = Y) (A B : τ) {D : Paper.Extension.Singleton.TypeCategory S}
    (fa : (inc).obj Y ⟶ (inc).obj ((M).obj (Silmaril.product A B)))
    (g : (inc).obj ((Y ⊗ (M).obj A) ⊗ (M).obj B) ⟶ D) :
    diagonalArrow S ((inc).obj X) ≫ (whiskerLeftFunctor S ((inc).obj X)).map ((inc).map (eqToHom e) ≫ fa) ≫
      (projection S).map (Paper.TypeCategory.unassociate (Φ := Φ) (show τ from X.obj.as) A B) ≫
        (inc).map (eqToHom (congrArg (fun Z => (Z ⊗ (M).obj A) ⊗ (M).obj B) e)) ≫ g =
    (inc).map (eqToHom e) ≫ diagonalArrow S ((inc).obj Y) ≫ (whiskerLeftFunctor S ((inc).obj Y)).map fa ≫
      (projection S).map (Paper.TypeCategory.unassociate (Φ := Φ) (show τ from Y.obj.as) A B) ≫ g := by
  subst e
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [Category.id_comp]

theorem transport₁ {X Y : Val} (e : X = Y) (A : τ) {D : Paper.Extension.Singleton.TypeCategory S}
    (fa : (inc).obj Y ⟶ (inc).obj ((M).obj A))
    (g : (inc).obj (Y ⊗ (M).obj A) ⟶ D) :
    diagonalArrow S ((inc).obj X) ≫ (whiskerLeftFunctor S ((inc).obj X)).map ((inc).map (eqToHom e) ≫ fa) ≫
        (inc).map (eqToHom (congrArg (fun Z => Z ⊗ (M).obj A) e)) ≫ g =
    (inc).map (eqToHom e) ≫ diagonalArrow S ((inc).obj Y) ≫ (whiskerLeftFunctor S ((inc).obj Y)).map fa ≫ g := by
  subst e
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [Category.id_comp]

theorem ctxObj_eq : (Γ : VCtx τ) → ctxObj (M) Γ = (M).obj (packedInputType Γ)
  | [] => rfl
  | A :: Γ => by
    change ctxObj (M) Γ ⊗ (M).obj A = _
    rw [ctxObj_eq Γ]
    rfl

theorem inputRecordIso_inv : (Γ : VCtx τ) → (inputRecordIso (M) Γ).inv = eqToHom (ctxObj_eq p Γ).symm
  | [] => rfl
  | A :: Γ => by
    simp only [inputRecordIso, Iso.trans_inv, Iso.symm_inv, MonoidalCategory.whiskerRightIso_inv,
      inputRecordIso_inv Γ, MonoidalCategory.eqToHom_whiskerRight]
    erw [Category.id_comp]

open WithInstructionFreeDestructure.LetComposition in
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (bind) in
theorem regionReadback_let₂
    (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)
    {Γ : VCtx τ} {L : LCtx τ} {A B : τ} {a : Tm Φ} {r : Region Φ}
    (ha : Tm.HasType Γ a (Silmaril.product A B)) (hr : HasType (B :: A :: Γ) r L)
    {fa : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj (Silmaril.product A B))}
    {fr : (inc).obj (ctxObj (M) (B :: A :: Γ)) ⟶ (inc).obj (labelObj (M) L)}
    (ra : RegionReadback p (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl ha)
      (fa ≫ (inc).map (labelInject (M) 0 rfl)))
    (rr : RegionReadback p hr fr) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    RegionReadback p (HasType.let₂ ha hr)
      (bind (inc) fa ((inc).map ((𝟙 _) ⊗ₘ ((M).productIso A B).hom) ≫
        (inc).map (ctxPairIso (M) Γ A B).hom ≫ fr)) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  unfold RegionReadback at ra rr ⊢
  rw [pack_let₂ p includeBind ha hr, retain_eq p ha, packedReturn_eq p ha, ra, rr]
  have k4 : (inc).map (labelInject (M) 0 rfl) ≫ (inc).map (packLabel (M) [Silmaril.product A B]) ≫
      untag p (Silmaril.product A B) = 𝟙 _ := by
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]; exact packLabel_untag p _
  have hpi : (inc).map ((𝟙 (ctxObj (M) Γ)) ⊗ₘ ((M).productIso A B).hom) = 𝟙 _ := by
    change (inc).map ((𝟙 _) ⊗ₘ (𝟙 _)) = _
    rw [MonoidalCategory.id_tensorHom_id, CategoryTheory.Functor.map_id]
  simp only [Category.assoc, k4, Category.comp_id, Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind, extend_eq p d, hpi, Category.id_comp,
    ctxPairIso, Iso.symm_hom, inc_map_associator_inv, inputRecordIso_inv]
  exact transport p (ctxObj_eq p Γ).symm A B fa (fr ≫ (inc).map (packLabel (M) L))

open WithInstructionFreeDestructure.LetComposition in
theorem regionReadback_let₁
    {Γ : VCtx τ} {L : LCtx τ} {A : τ} {a : Tm Φ} {r : Region Φ}
    (ha : Tm.HasType Γ a A) (hr : HasType (A :: Γ) r L)
    {fa : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj A)}
    {fr : (inc).obj (ctxObj (M) (A :: Γ)) ⟶ (inc).obj (labelObj (M) L)}
    (ra : RegionReadback p (HasType.br (L := [A]) (ℓ := 0) rfl ha) (fa ≫ (inc).map (labelInject (M) 0 rfl)))
    (rr : RegionReadback p hr fr) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    RegionReadback p (HasType.let₁ ha hr)
      (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind (inc) fa fr) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  unfold RegionReadback at ra rr ⊢
  rw [pack_let p ha hr, retain_eq p ha, packedReturn_eq p ha, ra, rr]
  have k4 : (inc).map (labelInject (M) 0 rfl) ≫ (inc).map (packLabel (M) [A]) ≫ untag p A = 𝟙 _ := by
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]; exact packLabel_untag p _
  simp only [Category.assoc, k4, Category.comp_id,
    Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind, extend_eq p d, inputRecordIso_inv]
  exact transport₁ p (ctxObj_eq p Γ).symm A fa (fr ≫ (inc).map (packLabel (M) L))

theorem eq_of_regionReadback {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} {hr : HasType Γ r L}
    {f g : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj (labelObj (M) L)}
    (hf : RegionReadback p hr f) (hg : RegionReadback p hr g) : f = g := by
  have e := hf.symm.trans hg
  have : IsIso (packLabel (M) L) := (packLabelIso (M) L).isIso_hom
  exact (cancel_mono _).1 ((cancel_epi _).1 e)

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadback
