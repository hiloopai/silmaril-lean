module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presentation.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Denotation.Preservation.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Generation.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.ExactPacking.Thms

/-! # The chosen model fixes generated arrows of its own quotient -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenGeneratedReadback

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Paper.Extension.Singleton.Generation
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)
open CfgEta.TypeCategory.ConstructorReification (fstMap sndMap unitMap)
open Paper.SingletonReification (packedDiagonal packedPair)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)
  (d : DistributorReturns p)

set_option hygiene false in
local notation "S" => p.Eqv
local notation "Q" => Paper.Extension.Singleton.TypeCategory S
local notation "Obj" => Paper.Extension.Singleton.ofType S
set_option hygiene false in
local notation "Val" => ValueCategory p
set_option hygiene false in
local notation "inc" => inclusion p
set_option hygiene false in
local notation "M" => typeModel p
local notation "U" => (Silmaril.unit : τ)

attribute [local instance] valueCartesian valueHasFiniteCoproducts valueBraided
local instance : Fact (StructuralValues.IncludesUnitEta S) := ⟨p.includesUnitEta⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

local instance : HasEff Φ Bool := noInstructions

set_option hygiene false in
local notation "idObj" => (fun A : τ => Iso.refl ((inc).obj ((M).obj A)))

set_option backward.isDefEq.respectTransparency false in
theorem map_id_coordinates {A B : τ} (f : Obj A ⟶ Obj B) :
    Generation.mapInCoordinates S (𝟭 Q) idObj f = f := by
  change 𝟙 _ ≫ f ≫ 𝟙 _ = f
  rw [Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The chosen terminal map is the syntax discard. -/
theorem inclusion_map_toUnit (A : τ) :
    (inc).map (CartesianMonoidalCategory.toUnit (⟨Obj A⟩ : Val)) = discardArrow S A := by
  have h := (CartesianMonoidalCategory.toUnit (⟨Obj A⟩ : Val)).2.2
  change _ ≫ discardArrow S U = discardArrow S A at h
  have eta : discardArrow S U = 𝟙 (Obj U) := unit_eta_of_include S p.includesUnitEta
  rw [eta, Category.comp_id] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem inclusion_map_fst (A B : τ) :
    (inc).map (CartesianMonoidalCategory.fst (⟨Obj A⟩ : Val) ⟨Obj B⟩) = productFst S A B :=
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem inclusion_map_snd (A B : τ) :
    (inc).map (CartesianMonoidalCategory.snd (⟨Obj A⟩ : Val) ⟨Obj B⟩) = productSnd S A B :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The chosen Cartesian diagonal is the syntax diagonal. -/
theorem inclusion_map_diagonal (A : τ) :
    (inc).map (CartesianMonoidalCategory.lift (𝟙 (⟨Obj A⟩ : Val)) (𝟙 _)) = diagonalArrow S (Obj A) := by
  let v := CartesianMonoidalCategory.lift (𝟙 (⟨Obj A⟩ : Val)) (𝟙 _)
  have hv : ProjectedCopyingReturn S false v.1 := v.2.1
  have hd : ProjectedCopyingReturn S false (diagonalArrow S (Obj A)) :=
    projected_branchValue_mem S false (.pair (.var (i := 0) rfl) (.var (i := 0) rfl))
  have vf : v.1 ≫ productFst S A A = 𝟙 _ :=
    congrArg (·.1) (CartesianMonoidalCategory.lift_fst (𝟙 (⟨Obj A⟩ : Val)) (𝟙 _))
  have vs : v.1 ≫ productSnd S A A = 𝟙 _ :=
    congrArg (·.1) (CartesianMonoidalCategory.lift_snd (𝟙 (⟨Obj A⟩ : Val)) (𝟙 _))
  have df : diagonalArrow S (Obj A) ≫ productFst S A A = 𝟙 _ := by
    have := pairing_fst_of_discard S (𝟙 (Obj A)) (𝟙 (Obj A)) (Category.id_comp _)
    simp only [pairArrows, CategoryTheory.Functor.map_id, Category.assoc] at this
    erw [Category.id_comp, Category.id_comp] at this
    exact this
  have ds : diagonalArrow S (Obj A) ≫ productSnd S A A = 𝟙 _ := by
    have := pairing_snd_of_discard S (𝟙 (Obj A)) (𝟙 (Obj A)) (Category.id_comp _)
    simp only [pairArrows, CategoryTheory.Functor.map_id, Category.assoc] at this
    erw [Category.id_comp, Category.id_comp] at this
    exact this
  exact projections_ext S false hv hd (vf.trans df.symm) (vs.trans ds.symm)

section Freyd

set_option hygiene false in
local notation "Coords" => Coordinates.ofModel (inc) (M)

set_option backward.isDefEq.respectTransparency false in
private theorem tensorIso_hom (X Y : Val) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    (Functor.StrongPremonoidal.tensorIso (J := inc) X Y).hom = 𝟙 _ ∧
      (Functor.StrongPremonoidal.tensorIso (J := inc) X Y).inv = 𝟙 _ := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  obtain ⟨h, eq⟩ := sharedTensor p d X Y
  rw [eq, show h = rfl from Subsingleton.elim _ _]
  exact ⟨rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem coords_tensorIso (A B : τ) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    ((Coords).tensorIso A B).hom = 𝟙 _ ∧ ((Coords).tensorIso A B).inv = 𝟙 _ := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  obtain ⟨h, h'⟩ := tensorIso_hom p d ((M).obj A) ((M).obj B)
  simp only [Coordinates.ofModel, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, h, h']
  constructor
  · change (inc).map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  · change 𝟙 _ ≫ (inc).map (𝟙 _) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem coords_inl (A B : τ) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    (sumCofan S A B).inl = coprod.inl ≫ ((Coords).sumIso A B).inv := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  change _ = coprod.inl ≫ ((PreservesColimitPair.iso (inc) ((M).obj A) ((M).obj B)).hom ≫
    (inc).map ((M).coprodIso A B).inv)
  rw [PreservesColimitPair.iso_hom, inl_coprodComparison_assoc, ← Functor.map_comp]
  have h := (Paper.Extension.Singleton.ValueCoproducts.valueSumIsColimit S false (copairPure p) A B).comp_coconePointUniqueUpToIso_inv
    (colimit.isColimit _) ⟨WalkingPair.left⟩
  exact (congrArg (inc).map h).symm

set_option backward.isDefEq.respectTransparency false in
private theorem coords_inr (A B : τ) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    (sumCofan S A B).inr = coprod.inr ≫ ((Coords).sumIso A B).inv := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  change _ = coprod.inr ≫ ((PreservesColimitPair.iso (inc) ((M).obj A) ((M).obj B)).hom ≫
    (inc).map ((M).coprodIso A B).inv)
  rw [PreservesColimitPair.iso_hom, inr_coprodComparison_assoc, ← Functor.map_comp]
  have h := (Paper.Extension.Singleton.ValueCoproducts.valueSumIsColimit S false (copairPure p) A B).comp_coconePointUniqueUpToIso_inv
    (colimit.isColimit _) ⟨WalkingPair.right⟩
  exact (congrArg (inc).map h).symm

set_option backward.isDefEq.respectTransparency false in
private theorem coords_sumIso (A B : τ) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    ((Coords).sumIso A B).hom = (sumIso S A B).hom := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  apply BinaryCofan.IsColimit.hom_ext (sumCofanIsColimit S A B)
  · rw [sumCofan_inl_sumIso_hom, coords_inl p d, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · rw [sumCofan_inr_sumIso_hom, coords_inr p d, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The identity functor preserves the chosen model's coordinates. -/
theorem identity_preserves :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    Preserves S (𝟭 Q) idObj (Coords) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  refine
    { discard := fun A => ?_, fst := fun A B => ?_, snd := fun A B => ?_, copy := fun A => ?_,
      inl := fun A B => ?_, inr := fun A B => ?_, left := fun Y A B f => ?_,
      right := fun Y A B f => ?_, iterate := fun f => ?_ }
  · rw [map_id_coordinates]
    exact (inclusion_map_toUnit p A).symm.trans (congrArg (inc).map (Category.comp_id _).symm)
  · rw [map_id_coordinates]
    exact (inclusion_map_fst p A B).symm.trans (congrArg (inc).map (Category.id_comp _).symm)
  · rw [map_id_coordinates]
    exact (inclusion_map_snd p A B).symm.trans (congrArg (inc).map (Category.id_comp _).symm)
  · rw [map_id_coordinates]
    exact (inclusion_map_diagonal p A).symm.trans (congrArg (inc).map (Category.comp_id _).symm)
  · rw [map_id_coordinates]
    exact coords_inl p d A B
  · rw [map_id_coordinates]
    exact coords_inr p d A B
  · rw [map_id_coordinates, map_id_coordinates, (coords_tensorIso p d Y A).1, (coords_tensorIso p d Y B).2,
      Category.id_comp, Category.comp_id]
    rfl
  · rw [map_id_coordinates, map_id_coordinates, (coords_tensorIso p d A Y).1, (coords_tensorIso p d B Y).2,
      Category.id_comp, Category.comp_id]
    rfl
  · rw [map_id_coordinates, map_id_coordinates, coords_sumIso]
    change _ = iterateSum S ((f ≫ (sumIso S _ _).hom) ≫ (sumIso S _ _).inv)
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

section Readback

variable {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ}

set_option backward.isDefEq.respectTransparency false in
/-- The chosen model's interpretation of its own quotient fixes every
generated arrow: both it and the identity preserve the chosen coordinates
and agree on primitives. -/
theorem denoteFunctor_map_generated
    (coherent :
      letI := valueDistributive p d
      letI := strongElgotOfDistributorReturns p d
      letI := instructions p
      RegionTypingCoherent (Φ := Φ) (inc) (M))
    (sound :
      letI := valueDistributive p d
      letI := strongElgotOfDistributorReturns p d
      letI := instructions p
      haveI := centralUnit p d
      haveI : RegionTypingCoherent (Φ := Φ) (inc) (M) := coherent
      SeedDenotes (Seed := S) (inc) (M))
    {A B : τ} {f : Obj A ⟶ Obj B} (hf : Generated S f) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    letI := instructions p
    haveI := centralUnit p d
    haveI : RegionTypingCoherent (Φ := Φ) (inc) (M) := coherent
    (denoteFunctor (inc) (M) (sharedTensor p d) sound).map f = f := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  let := instructions p
  have := centralUnit p d
  have : RegionTypingCoherent (Φ := Φ) (inc) (M) := coherent
  have h := mapInCoordinates_eq_of_generated S (denoteFunctor (inc) (M) (sharedTensor p d) sound)
    (fun A => Iso.refl ((inc).obj ((M).obj A))) (𝟭 Q) idObj (Coords)
    (denoteFunctor_preserves (inc) (M) (sharedTensor p d) sound) (identity_preserves p d)
    (fun q => by
      rw [denoteFunctor_map_primitive, map_id_coordinates]
      rfl) hf
  rw [map_id_coordinates] at h
  change 𝟙 _ ≫ _ ≫ 𝟙 _ = f at h
  rwa [Category.comp_id, Category.id_comp] at h

set_option backward.isDefEq.respectTransparency false in
/-- Generated packed arrows read back to the chosen model's native denotation
through the chosen input product and ordered exit coproduct isomorphisms. -/
theorem readback_of_generated
    (coherent :
      letI := valueDistributive p d
      letI := strongElgotOfDistributorReturns p d
      letI := instructions p
      RegionTypingCoherent (Φ := Φ) (inc) (M))
    (sound :
      letI := valueDistributive p d
      letI := strongElgotOfDistributorReturns p d
      letI := instructions p
      haveI := centralUnit p d
      haveI : RegionTypingCoherent (Φ := Φ) (inc) (M) := coherent
      SeedDenotes (Seed := S) (inc) (M))
    (hr : HasType Γ r L) (g : Generated S (packedBoundArrow S hr)) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    letI := instructions p
    packedBoundArrow S hr =
      (inc).map (inputRecordIso (M) Γ).inv ≫ denoteRegion (inc) (M) hr ≫ (inc).map (packLabel (M) L) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  let := instructions p
  have := centralUnit p d
  have : RegionTypingCoherent (Φ := Φ) (inc) (M) := coherent
  rw [← denoteFunctor_map_packedBoundArrow S (inc) (M) (sharedTensor p d) sound hr]
  exact (denoteFunctor_map_generated p d coherent sound g).symm

end Readback

end Freyd

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenGeneratedReadback
