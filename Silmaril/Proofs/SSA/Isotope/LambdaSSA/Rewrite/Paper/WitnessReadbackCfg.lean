module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackTerm
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgComposition
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Initial.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Iteration.Chosen.Laws.Thms

/-! # Per-witness readback of local CFGs in a chosen model -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCfg

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
  hiding Eqv pack_eq_iff
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback (RegionReadback)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition
  (orderedDispatch cfgRoute cfgRoute_typed routed routedArm_typed packedExitArg_branchValue cfgRowIndex
    cfgRowIndex_get cfgRow_typed)
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Paper.Extension.Singleton.ValueCoproducts (exactCopair)
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)

set_option hygiene false in
local notation "S" => p.Eqv
set_option hygiene false in
local notation "Obj" => ofType p.Eqv
set_option hygiene false in
local notation "wl" X => whiskerLeftFunctor p.Eqv (ofType p.Eqv X)

set_option backward.isDefEq.respectTransparency false

section Tags

/-- The literal tag of an ordered exit into the packed exit sum. -/
noncomputable abbrev tag {K : LCtx τ} {j : Nat} {A : τ} (hj : At K j A) : Obj A ⟶ Obj (packedExitType K) :=
  ofRegion S (ValueBranches.br (L := [packedExitType K]) (ℓ := 0) rfl
    (PackedCaseComposition.packedExitArg_typed hj (.var (i := 0) rfl : Tm.BranchValue [A] (.var 0 : Tm Φ) A)))

theorem tag_zero (A : τ) (K : LCtx τ) :
    tag p (K := A :: K) (j := 0) (A := A) rfl = (sumCofan S A (packedExitType K)).inl := by
  change _ = (projection S).map (Paper.TypeCategory.sumCofan _ _).inl
  rw [Paper.TypeCategory.sumCofan_inl]

theorem tag_succ (A : τ) {K : LCtx τ} {j : Nat} {B : τ} (hj : At K j B) :
    tag p (K := A :: K) (j := j + 1) hj = tag p hj ≫ (sumCofan S A (packedExitType K)).inr := by
  change _ = _ ≫ (projection S).map (Paper.TypeCategory.sumCofan _ _).inr
  rw [Paper.TypeCategory.sumCofan_inr, ← PackedLetComposition.ofRegion_seq]

/-- Arrows out of a record beside a packed exit sum are determined by the
whiskered exit tags. -/
theorem hom_ext_tags (X : τ) : ∀ (K : LCtx τ) {Z : TypeCategory S}
    (u v : Obj (Silmaril.product X (packedExitType K)) ⟶ Z),
    (∀ {j : Nat} {A : τ} (hj : At K j A), (wl X).map (tag p hj) ≫ u = (wl X).map (tag p hj) ≫ v) → u = v
  | [], Z, u, v, _ => by
    obtain ⟨hI⟩ := (Paper.StructurallyEmpty.right (A := X) Paper.StructurallyEmpty.empty).initial (Φ := Φ)
    obtain ⟨u₀, rfl⟩ := (projection S).map_surjective u
    obtain ⟨v₀, rfl⟩ := (projection S).map_surjective v
    exact congrArg _ (hI.hom_ext u₀ v₀)
  | A :: K, Z, u, v, h => by
    apply BinaryCofan.IsColimit.hom_ext (CoproductDistributivity.whiskeredSumIsColimit S X A (packedExitType K))
    · have := h (show At (A :: K) 0 A from rfl)
      rw [tag_zero] at this
      exact this
    · have ih := hom_ext_tags X K ((wl X).map (sumCofan S A (packedExitType K)).inr ≫ u)
        ((wl X).map (sumCofan S A (packedExitType K)).inr ≫ v) (fun {j} {B} hj => by
          have := h (show At (A :: K) (j + 1) B from hj)
          rw [tag_succ, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc] at this
          simpa only [Category.assoc] using this)
      exact ih

theorem dist_inl (X A B : τ) :
    (wl X).map (sumCofan S A B).inl ≫ ofRegion S (CfgEta.TypeCategory.Retained.distributorRegion_typed (Φ := Φ) X A B) =
      (sumCofan S (Silmaril.product X A) (Silmaril.product X B)).inl :=
  ((ChosenDistributor.projectedDistributor_eq_iff S X A B _).1 rfl).1

theorem dist_inr (X A B : τ) :
    (wl X).map (sumCofan S A B).inr ≫ ofRegion S (CfgEta.TypeCategory.Retained.distributorRegion_typed (Φ := Φ) X A B) =
      (sumCofan S (Silmaril.product X A) (Silmaril.product X B)).inr :=
  ((ChosenDistributor.projectedDistributor_eq_iff S X A B _).1 rfl).2

theorem inl_exactCopair {A B : τ} {Z : TypeCategory S} (f : Obj A ⟶ Z) (g : Obj B ⟶ Z) :
    (sumCofan S A B).inl ≫ exactCopair S f g = f :=
  (sumCofanIsColimit S A B).fac (BinaryCofan.mk f g) ⟨WalkingPair.left⟩

theorem inr_exactCopair {A B : τ} {Z : TypeCategory S} (f : Obj A ⟶ Z) (g : Obj B ⟶ Z) :
    (sumCofan S A B).inr ≫ exactCopair S f g = g :=
  (sumCofanIsColimit S A B).fac (BinaryCofan.mk f g) ⟨WalkingPair.right⟩

/-- The ordered dispatcher runs the row of each whiskered tag. -/
theorem dispatch_tag (X D : τ) : ∀ (K : LCtx τ)
    (rows : ∀ i : Fin K.length, Obj (Silmaril.product X (K.get i)) ⟶ Obj D) (i : Fin K.length),
    (wl X).map (tag p (K := K) (j := i) (A := K.get i) (by simp [At])) ≫ orderedDispatch S X D K rows = rows i
  | [], _, i => i.elim0
  | A :: K, rows, ⟨0, _⟩ => by
    change (wl X).map (tag p (K := A :: K) (j := 0) (A := A) rfl) ≫ _ = _
    rw [tag_zero]
    simp only [orderedDispatch]
    rw [← Category.assoc, dist_inl, inl_exactCopair]
  | A :: K, rows, ⟨k + 1, hk⟩ => by
    have hk' : k < K.length := Nat.lt_of_succ_lt_succ hk
    change (wl X).map (tag p (K := A :: K) (j := k + 1) (A := K.get ⟨k, hk'⟩) (by simp [At])) ≫ _ = _
    rw [tag_succ]
    simp only [orderedDispatch, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← Category.assoc ((wl X).map (sumCofan S A (packedExitType K)).inr), dist_inr, inr_exactCopair]
    exact dispatch_tag X D K (fun i => rows i.succ) ⟨k, hk'⟩

theorem route_eq (X : τ) (K M : LCtx τ) {k : Nat} (hk : K.length = k) :
    ofRegion S (cfgRoute_typed (Φ := Φ) X K M hk) =
      orderedDispatch S X _ (K ++ M)
        (fun i => ofRegion S (Paper.RetainedLet.unpackBody_typed (routedArm_typed (Φ := Φ) X K M hk i))) := by
  change ofRegion S (Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback.dispatcherRep
    X (K ++ M) _).property = _
  exact PackedCfgComposition.dispatcherRep_eq p _ _ _ _

theorem arm_local (X : τ) (K M : LCtx τ) {k : Nat} (hk : K.length = k) (i : Fin (K ++ M).length)
    (h : (i : Nat) < k) (hl : At K i ((K ++ M).get i)) :
    ofRegion S (Paper.RetainedLet.unpackBody_typed (routedArm_typed (Φ := Φ) X K M hk i)) =
      (wl X).map (tag p hl) ≫ (sumCofan S (packedExitType M) (Silmaril.product X (packedExitType K))).inr := by
  have hv : Tm.BranchValue [(K ++ M).get i] (packedExitArg i (.var 0) : Tm Φ) (packedExitType K) :=
    packedExitArg_branchValue hl (.var (i := 0) rfl)
  have hw := CfgEta.TypeCategory.whiskerLeftRegion_typed X (.br (ℓ := 0) (L := [packedExitType K]) rfl hv)
  have hinr : ValueBranches [Silmaril.product X (packedExitType K)] (.br 0 (.inr (.var 0)) : Region Φ)
      [Silmaril.coprod (packedExitType M) (Silmaril.product X (packedExitType K))] :=
    .br rfl (.inr (.var (i := 0) rfl))
  have e : ofRegion S (Paper.RetainedLet.unpackBody_typed (routedArm_typed (Φ := Φ) X K M hk i)) =
      ofRegion S hw ≫ ofRegion S hinr := by
    rw [← PackedLetComposition.ofRegion_seq p hw hinr]
    apply PackedCfgComposition.ofRegion_congr p
    simp only [Paper.RetainedLet.unpackBody, routed, h, ite_true, CfgEta.TypeCategory.whiskerLeftRegion,
      CfgEta.TypeCategory.whiskerLeftBody, Region.renameVars, Region.lsubst, Region.substVars,
      Region.liftLSubstVars, Tm.rename, Tm.subst, PackedCfgComposition.packedExitArg_rename]
    rfl
  have ew : ofRegion S hw = (wl X).map (ofRegion S (.br (ℓ := 0) (L := [packedExitType K]) rfl hv)) :=
    ((whiskerLeft_map S _).trans (congrArg (projection S).map
      (Paper.TypeCategory.whiskerLeft_ofRegion X _))).symm
  rw [e, ew]
  change _ = _ ≫ (projection S).map (Paper.TypeCategory.sumCofan _ _).inr
  rw [Paper.TypeCategory.sumCofan_inr]

theorem arm_outer (X : τ) (K M : LCtx τ) {k : Nat} (hk : K.length = k) (i : Fin (K ++ M).length)
    (h : ¬ (i : Nat) < k) (hl : At M (i - k) ((K ++ M).get i)) :
    ofRegion S (Paper.RetainedLet.unpackBody_typed (routedArm_typed (Φ := Φ) X K M hk i)) =
      productSnd S X ((K ++ M).get i) ≫ tag p hl ≫
        (sumCofan S (packedExitType M) (Silmaril.product X (packedExitType K))).inl := by
  have hv : Tm.BranchValue [(K ++ M).get i] (.inl (packedExitArg (i - k) (.var 0)) : Tm Φ)
      (Silmaril.coprod (packedExitType M) (Silmaril.product X (packedExitType K))) :=
    .inl (packedExitArg_branchValue hl (.var (i := 0) rfl))
  have hs := CfgEta.TypeCategory.productSndBranches (Φ := Φ) X ((K ++ M).get i)
  have e : ofRegion S (Paper.RetainedLet.unpackBody_typed (routedArm_typed (Φ := Φ) X K M hk i)) =
      ofRegion S hs ≫ ofRegion S (.br (ℓ := 0) rfl hv) := by
    rw [← PackedLetComposition.ofRegion_seq p hs (.br (ℓ := 0) rfl hv)]
    apply PackedCfgComposition.ofRegion_congr p
    simp only [Paper.RetainedLet.unpackBody, routed, h, ite_false, Region.renameVars, Region.lsubst,
      Region.liftLSubstVars, Region.substVars, Tm.rename, Tm.subst, PackedCfgComposition.packedExitArg_rename,
      PackedCfgComposition.packedExitArg_subst, Silmaril.DeBruijn.lift]
    rfl
  rw [e]
  congr 1
  change _ = _ ≫ (projection S).map (Paper.TypeCategory.sumCofan _ _).inl
  rw [Paper.TypeCategory.sumCofan_inl, ← PackedLetComposition.ofRegion_seq]

theorem route_tag (X : τ) (K M : LCtx τ) {k : Nat} (hk : K.length = k) {j : Nat} {A : τ}
    (hj : At (K ++ M) j A) :
    (wl X).map (tag p hj) ≫ ofRegion S (cfgRoute_typed (Φ := Φ) X K M hk) =
      if h : j < k then (wl X).map (tag p (K := K) (j := j) (A := A) (by
          subst hk; exact (List.getElem?_append_left h).symm.trans hj)) ≫
        (sumCofan S (packedExitType M) (Silmaril.product X (packedExitType K))).inr
      else productSnd S X A ≫ tag p (K := M) (j := j - k) (A := A) (by
          subst hk; exact (List.getElem?_append_right (Nat.le_of_not_lt h)).symm.trans hj) ≫
        (sumCofan S (packedExitType M) (Silmaril.product X (packedExitType K))).inl := by
  have hlt : j < (K ++ M).length := (List.getElem?_eq_some_iff.1 hj).1
  let i : Fin (K ++ M).length := ⟨j, hlt⟩
  have eA : (K ++ M).get i = A := by
    have h1 : (K ++ M)[j]? = some ((K ++ M).get i) := by simp [i]
    exact Option.some.inj (h1.symm.trans hj)
  subst eA
  rw [route_eq p X K M hk]
  refine (dispatch_tag p X _ (K ++ M) _ i).trans ?_
  split_ifs with h
  · exact arm_local p X K M hk i h _
  · exact arm_outer p X K M hk i h _

end Tags

section Chosen

variable (d : DistributorReturns p)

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

local instance : HasEff Φ Bool := noInstructions

/-- The chosen label split of an appended label context on each label. -/
theorem labelInject_labelAppendSplit (K N : LCtx τ) {j : Nat} {A : τ} (hj : At (K ++ N) j A) :
    labelInject (M) j hj ≫ labelAppendSplit (M) K N =
      if h : j < K.length then labelInject (M) j (show At K j A from
          (List.getElem?_append_left h).symm.trans hj) ≫ coprod.inr
      else labelInject (M) (j - K.length) (show At N (j - K.length) A from
          (List.getElem?_append_right (Nat.le_of_not_lt h)).symm.trans hj) ≫ coprod.inl := by
  have hlt : j < (K ++ N).length := (List.getElem?_eq_some_iff.1 hj).1
  have eA : (K ++ N).get ⟨j, hlt⟩ = A := by
    have h1 : (K ++ N)[j]? = some ((K ++ N).get ⟨j, hlt⟩) := by simp
    exact Option.some.inj (h1.symm.trans hj)
  subst eA
  simp only [labelInject, labelAppendSplit, eqToHom_refl, Category.id_comp, Category.assoc]
  erw [Sigma.ι_comp_desc]
  split_ifs with h
  · simp only [labelAppendRoute, h, dite_true]
    simp only [labelInject, Category.assoc]
  · simp only [labelAppendRoute, h, dite_false]
    simp only [labelInject, Category.assoc]

theorem tag_eq {K : LCtx τ} {j : Nat} {A : τ} (hj : At K j A) :
    tag p hj = (inc).map (labelInject (M) j hj) ≫ (inc).map (packLabel (M) K) := by
  rw [← CategoryTheory.Functor.map_comp, labelInject_packLabel, WitnessReadbackTerm.inc_map_packedLabelInject p hj]

theorem tag_unpack {K : LCtx τ} {j : Nat} {A : τ} (hj : At K j A) :
    tag p hj ≫ (inc).map (unpackLabel (M) K) = (inc).map (labelInject (M) j hj) := by
  rw [tag_eq, Category.assoc, ← CategoryTheory.Functor.map_comp, packLabel_unpackLabel, CategoryTheory.Functor.map_id,
    Category.comp_id]

include d in
/-- The packed route after the ordered exit encoding is the chosen label split
of the appended label context, distributed over the record. -/
theorem entry_core (X : Val) (K N : LCtx τ) {k : Nat} (hk : K.length = k) {Z : TypeCategory S}
    (F : Obj (packedExitType N) ⟶ Z)
    (G : Obj (Silmaril.product (show τ from X.obj.as) (packedExitType K)) ⟶ Z) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    (wl (show τ from X.obj.as)).map ((inc).map (packLabel (M) (K ++ N))) ≫
        ofRegion S (cfgRoute_typed (Φ := Φ) (show τ from X.obj.as) K N hk) ≫ exactCopair S F G =
      (inc).map (X ◁ labelAppendSplit (M) K N) ≫
        (inc).map (DistributiveTensor.leftIso X (labelObj (M) N) (labelObj (M) K)).inv ≫
          Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.splitMapCoprod (inc)
            (X ⊗ labelObj (M) N) (X ⊗ labelObj (M) K) ≫
            coprod.desc ((inc).map (CartesianMonoidalCategory.snd X (labelObj (M) N)) ≫
              (inc).map (packLabel (M) N) ≫ F)
              ((wl (show τ from X.obj.as)).map ((inc).map (packLabel (M) K)) ≫ G) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  subst hk
  have : IsIso (unpackLabel (M) (K ++ N)) := (packLabelIso (M) (K ++ N)).isIso_inv
  rw [← cancel_epi ((wl (show τ from X.obj.as)).map ((inc).map (unpackLabel (M) (K ++ N))))]
  apply hom_ext_tags p (show τ from X.obj.as) (K ++ N)
  intro j A hj
  have key₁ : (wl (show τ from X.obj.as)).map (tag p hj) ≫
      (wl (show τ from X.obj.as)).map ((inc).map (unpackLabel (M) (K ++ N))) =
      (wl (show τ from X.obj.as)).map ((inc).map (labelInject (M) j hj)) := by
    rw [← CategoryTheory.Functor.map_comp, tag_unpack]
  erw [reassoc_of% key₁, reassoc_of% key₁]
  conv_lhs => rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← tag_eq, ← Category.assoc, route_tag]
  have hw := WitnessReadbackTerm.inc_map_whiskerLeft p d X (labelInject (M) j hj)
  conv_rhs => erw [← hw]
  conv_rhs => rw [← Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← MonoidalCategory.whiskerLeft_comp, labelInject_labelAppendSplit]
  split_ifs with h
  · rw [Category.assoc, inr_exactCopair, MonoidalCategory.whiskerLeft_comp, CategoryTheory.Functor.map_comp,
      Category.assoc]
    erw [reassoc_of% (WitnessReadbackTerm.distribute_inr p d X (labelObj (M) N) (labelObj (M) K)), coprod.inr_desc]
    rw [WitnessReadbackTerm.inc_map_whiskerLeft p d, tag_eq, CategoryTheory.Functor.map_comp]
    simp only [Category.assoc]
    rfl
  · simp only [Category.assoc]
    rw [inl_exactCopair, MonoidalCategory.whiskerLeft_comp, CategoryTheory.Functor.map_comp, Category.assoc]
    erw [reassoc_of% (WitnessReadbackTerm.distribute_inl p d X (labelObj (M) N) (labelObj (M) K)), coprod.inl_desc]
    have hsnd : (inc).map (X ◁ labelInject (M) (j - K.length)
        (show At N (j - K.length) A from (List.getElem?_append_right (Nat.le_of_not_lt h)).symm.trans hj)) ≫
        (inc).map (CartesianMonoidalCategory.snd X (labelObj (M) N)) =
        (inc).map (CartesianMonoidalCategory.snd X ((M).obj A)) ≫ (inc).map (labelInject (M) (j - K.length)
          (show At N (j - K.length) A from (List.getElem?_append_right (Nat.le_of_not_lt h)).symm.trans hj)) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        CartesianMonoidalCategory.whiskerLeft_snd]
    rw [reassoc_of% hsnd, tag_eq]
    simp only [Category.assoc]
    congr 1

/-- The step iterated by the chosen contextual loop. -/
noncomputable abbrev loopStep (X : Val) {A' A B : Val} (body : (inc).obj (X ⊗ A') ⟶ (inc).obj (B ⨿ A)) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    (inc).obj (X ⊗ A') ⟶ (inc).obj (X ⊗ B) ⨿ (inc).obj (X ⊗ A) :=
  letI := valueDistributive p d
  letI := strongElgotOfDistributorReturns p d
  (inc).map (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst X A') (𝟙 (X ⊗ A'))) ≫
    Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.retainLeft (inc) body ≫
    (inc).map (DistributiveTensor.leftIso X B A).inv ≫
    Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.splitMapCoprod (inc) (X ⊗ B) (X ⊗ A)

include d in
/-- Transport the chosen contextual loop along the ordered label encoding: it
is the syntax iteration of any packed step agreeing with the chosen step on
every local tag. -/
theorem loop_core (X : Val) (K N : LCtx τ)
    (body : (inc).obj (X ⊗ labelObj (M) K) ⟶ (inc).obj (labelObj (M) N ⨿ labelObj (M) K))
    (D : Obj (Silmaril.product (show τ from X.obj.as) (packedExitType K)) ⟶
      Obj (Silmaril.coprod (packedExitType N) (Silmaril.product (show τ from X.obj.as) (packedExitType K))))
    (comm : ∀ {j : Nat} {A : τ} (hj : At K j A),
      letI := valueDistributive p d
      letI := strongElgotOfDistributorReturns p d
      (inc).map (X ◁ labelInject (M) j hj) ≫ loopStep p d X body ≫
        coprod.map ((inc).map (CartesianMonoidalCategory.snd X (labelObj (M) N)) ≫ (inc).map (packLabel (M) N))
          ((wl (show τ from X.obj.as)).map ((inc).map (packLabel (M) K))) =
        (wl (show τ from X.obj.as)).map (tag p hj) ≫ D ≫ (sumIso S _ _).hom) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.contextualLoop (inc) body ≫
        (inc).map (packLabel (M) N) =
      (wl (show τ from X.obj.as)).map ((inc).map (packLabel (M) K)) ≫ iterateSum S D := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  let h : (inc).obj (X ⊗ labelObj (M) K) ≅ Obj (Silmaril.product (show τ from X.obj.as) (packedExitType K)) :=
    (wl (show τ from X.obj.as)).mapIso ((inc).mapIso (packLabelIso (M) K))
  have hh : h.hom = (wl (show τ from X.obj.as)).map ((inc).map (packLabel (M) K)) := rfl
  have hinv : h.inv = (wl (show τ from X.obj.as)).map ((inc).map (unpackLabel (M) K)) := rfl
  unfold Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.contextualLoop
  rw [Category.assoc]
  change iterateChosen S _ ≫ _ = _
  rw [iterateChosen_naturality S]
  have square : (loopStep p d X body ≫ coprod.map
      ((inc).map (CartesianMonoidalCategory.snd X (labelObj (M) N)) ≫ (inc).map (packLabel (M) N)) (𝟙 _)) ≫
      coprod.map (𝟙 _) h.hom = h.hom ≫ (D ≫ (sumIso S _ _).hom) := by
    rw [Category.assoc, coprod.map_map, Category.comp_id, Category.id_comp, ← cancel_epi h.inv, Iso.inv_hom_id_assoc]
    apply hom_ext_tags p (show τ from X.obj.as) K
    intro j A hj
    rw [← comm hj, hinv, ← Category.assoc, ← CategoryTheory.Functor.map_comp, tag_unpack]
    have hw := WitnessReadbackTerm.inc_map_whiskerLeft p d X (labelInject (M) j hj)
    erw [← hw]
    rfl
  have u := uniformity_of_iso S h _ _ square
  change iterateChosen S _ = _
  rw [u, hh]
  congr 1
  change iterateSum S ((D ≫ (sumIso S _ _).hom) ≫ (sumIso S _ _).inv) = _
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

include d in
theorem retainLeft_eq (X : Val) {A B : Val} (k : (inc).obj A ⟶ (inc).obj B) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.retainLeft (inc) (R := X) k =
      (whiskerLeftFunctor S ((inc).obj X)).map k := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  obtain ⟨h, eq⟩ := sharedTensor p d X A
  obtain ⟨h', eq'⟩ := sharedTensor p d X B
  simp only [Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.retainLeft, eq, eq',
    eqToIso_refl, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id, PremonoidalCategory.leftTensor,
    PremonoidalCategory.id_whiskerRight]
  erw [Category.id_comp]
  rfl

theorem sumIso_hom_eq (A B : τ) : (sumIso S A B).hom = exactCopair S coprod.inl coprod.inr := by
  apply BinaryCofan.IsColimit.hom_ext (sumCofanIsColimit S A B)
  · rw [sumCofan_inl_sumIso_hom, inl_exactCopair]
  · rw [sumCofan_inr_sumIso_hom, inr_exactCopair]

include d in
theorem exchange_pk (P Z : τ) (K : LCtx τ) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    (wl (Silmaril.product P Z)).map ((inc).map (packLabel (M) K)) ≫
        (whiskerRightFunctor S (Obj (packedExitType K))).map (productFst S P Z) =
      (whiskerRightFunctor S ((inc).obj (labelObj (M) K))).map (productFst S P Z) ≫
        (wl P).map ((inc).map (packLabel (M) K)) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  have h1 := WitnessReadbackTerm.inc_map_whiskerLeft p d ((M).obj P ⊗ (M).obj Z) (packLabel (M) K)
  have h2 := WitnessReadbackTerm.inc_map_whiskerRight p d (CartesianMonoidalCategory.fst ((M).obj P) ((M).obj Z))
    ((M).obj (packedExitType K))
  have h3 := WitnessReadbackTerm.inc_map_whiskerRight p d (CartesianMonoidalCategory.fst ((M).obj P) ((M).obj Z))
    (labelObj (M) K)
  have h4 := WitnessReadbackTerm.inc_map_whiskerLeft p d ((M).obj P) (packLabel (M) K)
  have ex := congrArg (inc).map (MonoidalCategory.whisker_exchange (CartesianMonoidalCategory.fst ((M).obj P) ((M).obj Z))
    (packLabel (M) K))
  simp only [CategoryTheory.Functor.map_comp] at ex
  erw [h1, h2, h3, h4] at ex
  exact ex

/-- A packed row step: retain the row record, run the packed row, keep the capture, and route. -/
noncomputable abbrev rowStepQ (P Z : τ) (K N : LCtx τ) {k : Nat} (hk : K.length = k)
    (G : Obj (Silmaril.product P Z) ⟶ Obj (packedExitType (K ++ N))) :
    Obj (Silmaril.product P Z) ⟶ Obj (Silmaril.coprod (packedExitType N) (Silmaril.product P (packedExitType K))) :=
  diagonalArrow S (Obj (Silmaril.product P Z)) ≫ (wl (Silmaril.product P Z)).map G ≫
    (whiskerRightFunctor S (Obj (packedExitType (K ++ N)))).map (productFst S P Z) ≫
      ofRegion S (cfgRoute_typed (Φ := Φ) P K N hk)

include d in
/-- On a row, the packed step followed by the sum comparison is the chosen
loop step: duplicate the record, keep the capture, run the row and split its
label between the outer exits and the repeat state. -/
theorem row_core (P Z : τ) (K N : LCtx τ) {k : Nat} (hk : K.length = k)
    (g : (inc).obj ((M).obj P ⊗ (M).obj Z) ⟶ (inc).obj (labelObj (M) (K ++ N))) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    rowStepQ p P Z K N hk (g ≫ (inc).map (packLabel (M) (K ++ N))) ≫ (sumIso S _ _).hom =
      (inc).map (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst ((M).obj P) ((M).obj Z)) (𝟙 _)) ≫
        Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.retainLeft (inc)
          (g ≫ (inc).map (labelAppendSplit (M) K N)) ≫
        (inc).map (DistributiveTensor.leftIso ((M).obj P) (labelObj (M) N) (labelObj (M) K)).inv ≫
        Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.splitMapCoprod (inc)
          ((M).obj P ⊗ labelObj (M) N) ((M).obj P ⊗ labelObj (M) K) ≫
        coprod.map ((inc).map (CartesianMonoidalCategory.snd ((M).obj P) (labelObj (M) N)) ≫
          (inc).map (packLabel (M) N)) ((wl P).map ((inc).map (packLabel (M) K))) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  rw [sumIso_hom_eq]
  simp only [rowStepQ, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((wl (Silmaril.product P Z)).map ((inc).map (packLabel (M) (K ++ N)))),
    exchange_pk p d, Category.assoc]
  have ec := entry_core p d ((M).obj P) K N hk (coprod.inl : Obj (packedExitType N) ⟶ _)
    (coprod.inr : Obj (Silmaril.product P (packedExitType K)) ⟶ _)
  erw [ec]
  rw [retainLeft_eq p d, CategoryTheory.Functor.map_comp]
  have hlift : (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst ((M).obj P) ((M).obj Z)) (𝟙 _)) =
      CartesianMonoidalCategory.lift (𝟙 ((M).obj P ⊗ (M).obj Z)) (𝟙 _) ≫
        (CartesianMonoidalCategory.fst ((M).obj P) ((M).obj Z) ▷ ((M).obj P ⊗ (M).obj Z)) := by
    rw [CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp]
  rw [hlift, CategoryTheory.Functor.map_comp, Category.assoc]
  erw [ChosenGeneratedReadback.inclusion_map_diagonal p (Silmaril.product P Z)]
  congr 1
  have hc := (FreydCategory.image_central (inc) (CartesianMonoidalCategory.fst ((M).obj P) ((M).obj Z))).1 g
  simp only [PremonoidalCategory.leftTensor, PremonoidalCategory.rightTensor] at hc
  have hr := WitnessReadbackTerm.inc_map_whiskerRight p d (CartesianMonoidalCategory.fst ((M).obj P) ((M).obj Z))
    ((M).obj P ⊗ (M).obj Z)
  have hl := WitnessReadbackTerm.inc_map_whiskerLeft p d ((M).obj P) (labelAppendSplit (M) K N)
  have key : (whiskerRightFunctor S ((inc).obj ((M).obj P ⊗ (M).obj Z))).map
      ((inc).map (CartesianMonoidalCategory.fst ((M).obj P) ((M).obj Z))) ≫
      (whiskerLeftFunctor S ((inc).obj ((M).obj P))).map g =
      (whiskerLeftFunctor S ((inc).obj ((M).obj P ⊗ (M).obj Z))).map g ≫
        (whiskerRightFunctor S ((inc).obj (labelObj (M) (K ++ N)))).map
          ((inc).map (CartesianMonoidalCategory.fst ((M).obj P) ((M).obj Z))) := hc
  erw [hr]
  simp only [Category.assoc]
  rw [reassoc_of% key]
  erw [← hl]
  congr 3
  congr 2
  apply coprod.hom_ext
  · rw [coprod.inl_desc, coprod.inl_map, Category.assoc]
    rfl
  · rw [coprod.inr_desc, coprod.inr_map]
    rfl

theorem labelInject_toFinite {n : Nat} (R : Fin n → τ) (i : Fin n) (hj : At (List.ofFn R) i (R i)) :
    labelInject (M) i hj ≫ labelObjToFinite (M) R = finiteLabelInject (M) R i := by
  simp only [labelInject, labelObjToFinite, Category.assoc]
  erw [Sigma.ι_comp_desc]
  simp

include d in
theorem loopStep_pre (X : Val) {A A' B : Val} (v : A' ⟶ A) (body : (inc).obj (X ⊗ A) ⟶ (inc).obj (B ⨿ A)) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    (inc).map (X ◁ v) ≫ loopStep p d X body =
      loopStep p d X ((inc).map (X ◁ v) ≫ body) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  simp only [loopStep, retainLeft_eq p d, CategoryTheory.Functor.map_comp]
  have hv : (X ◁ v) ≫ CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst X A) (𝟙 (X ⊗ A)) =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst X A') (𝟙 (X ⊗ A')) ≫ (X ◁ (X ◁ v)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hv, CategoryTheory.Functor.map_comp, Category.assoc,
    WitnessReadbackTerm.inc_map_whiskerLeft p d X (X ◁ v), ← Category.assoc ((whiskerLeftFunctor S _).map _),
    ← CategoryTheory.Functor.map_comp]

theorem labelInject_congr {K : LCtx τ} {j : Nat} {A A' : τ} (e : A = A') (hj : At K j A) (hj' : At K j A') :
    labelInject (M) j hj = eqToHom (congrArg (M).obj e) ≫ labelInject (M) j hj' := by
  subst e
  simp

include d in
/-- The packed local CFG equals the chosen CFG witness at a generic record,
given the chosen entry and rows and their packed counterparts. -/
theorem cfg_core (P : τ) {n : Nat} (R : Fin (n + 1) → τ) (N : LCtx τ)
    (fe : (inc).obj ((M).obj P) ⟶ (inc).obj (labelObj (M) (List.ofFn R ++ N)))
    (fb : ∀ i, (inc).obj ((M).obj P ⊗ (M).obj (R i)) ⟶ (inc).obj (labelObj (M) (List.ofFn R ++ N)))
    (collective : (inc).obj ((M).obj P ⊗ finiteLabelObj (M) R) ⟶ (inc).obj (labelObj (M) (List.ofFn R ++ N)))
    (restrict : ∀ i, (inc).map ((𝟙 ((M).obj P)) ⊗ₘ finiteLabelInject (M) R i) ≫ collective = fb i)
    (Pe : Obj P ⟶ Obj (packedExitType (List.ofFn R ++ N))) (hPe : Pe = fe ≫ (inc).map (packLabel (M) _))
    (G : ∀ j : Fin (List.ofFn R).length,
      Obj (Silmaril.product P ((List.ofFn R).get j)) ⟶ Obj (packedExitType (List.ofFn R ++ N)))
    (hG : ∀ j, G j = (inc).map ((M).obj P ◁ eqToHom (congrArg (M).obj (cfgRowIndex_get R j))) ≫
      fb (cfgRowIndex R j) ≫ (inc).map (packLabel (M) _)) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    diagonalArrow S (Obj P) ≫ (wl P).map Pe ≫
        ofRegion S (cfgRoute_typed (Φ := Φ) P (List.ofFn R) N (List.length_ofFn (f := R))) ≫
          exactCopair S (𝟙 _) (iterateSum S (orderedDispatch S P _ (List.ofFn R)
            (fun j => rowStepQ p P ((List.ofFn R).get j) (List.ofFn R) N (List.length_ofFn (f := R)) (G j)))) =
      Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.caseWithContext (inc)
          (fe ≫ (inc).map (labelAppendSplit (M) (List.ofFn R) N))
          ((inc).map (CartesianMonoidalCategory.snd ((M).obj P) (labelObj (M) N)))
          (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.contextualLoop (inc)
            ((inc).map ((𝟙 ((M).obj P)) ⊗ₘ labelObjToFinite (M) R) ≫ collective ≫
              (inc).map (labelAppendSplit (M) (List.ofFn R) N))) ≫
        (inc).map (packLabel (M) N) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  have loop := loop_core p d ((M).obj P) (List.ofFn R) N
    ((inc).map ((𝟙 ((M).obj P)) ⊗ₘ labelObjToFinite (M) R) ≫ collective ≫
      (inc).map (labelAppendSplit (M) (List.ofFn R) N))
    (orderedDispatch S P _ (List.ofFn R)
      (fun j => rowStepQ p P ((List.ofFn R).get j) (List.ofFn R) N (List.length_ofFn (f := R)) (G j)))
    (fun {j} {A} hj => by
      have hlt : j < (List.ofFn R).length := (List.getElem?_eq_some_iff.1 hj).1
      have eA : (List.ofFn R).get ⟨j, hlt⟩ = A := by
        have h1 : (List.ofFn R)[j]? = some ((List.ofFn R).get ⟨j, hlt⟩) := by simp
        exact Option.some.inj (h1.symm.trans hj)
      subst eA
      let i : Fin (n + 1) := cfgRowIndex R ⟨j, hlt⟩
      have e := cfgRowIndex_get R ⟨j, hlt⟩
      have hRi : At (List.ofFn R) j (R i) := e ▸ hj
      erw [reassoc_of% (dispatch_tag p P _ (List.ofFn R) _ ⟨j, hlt⟩)]
      have rc := row_core p d P ((List.ofFn R).get ⟨j, hlt⟩) (List.ofFn R) N (List.length_ofFn (f := R))
        ((inc).map ((M).obj P ◁ eqToHom (congrArg (M).obj e)) ≫ fb i)
      rw [Category.assoc ((inc).map ((M).obj P ◁ eqToHom (congrArg (M).obj e))) (fb i)] at rc
      rw [hG]
      erw [rc]
      have hr : (inc).map ((M).obj P ◁ labelInject (M) j hRi) ≫
          (inc).map ((𝟙 ((M).obj P)) ⊗ₘ labelObjToFinite (M) R) ≫ collective = fb i := by
        rw [← restrict i, ← Category.assoc, ← CategoryTheory.Functor.map_comp, MonoidalCategory.id_tensorHom,
          ← MonoidalCategory.whiskerLeft_comp]
        erw [labelInject_toFinite p R i hRi]
        rw [MonoidalCategory.id_tensorHom]
      have hbody : (inc).map ((M).obj P ◁ labelInject (M) j hj) ≫
          ((inc).map ((𝟙 ((M).obj P)) ⊗ₘ labelObjToFinite (M) R) ≫ collective ≫
            (inc).map (labelAppendSplit (M) (List.ofFn R) N)) =
          ((inc).map ((M).obj P ◁ eqToHom (congrArg (M).obj e)) ≫ fb i) ≫
            (inc).map (labelAppendSplit (M) (List.ofFn R) N) := by
        rw [labelInject_congr p e hj hRi, MonoidalCategory.whiskerLeft_comp, CategoryTheory.Functor.map_comp,
          Category.assoc, reassoc_of% hr, Category.assoc]
      rw [← Category.assoc]
      erw [loopStep_pre p d ((M).obj P) (labelInject (M) j hj) _]
      rw [hbody]
      simp only [loopStep, Category.assoc]
      rfl)
  have ec := entry_core p d ((M).obj P) (List.ofFn R) N (List.length_ofFn (f := R)) (𝟙 _)
    (iterateSum S (orderedDispatch S P _ (List.ofFn R)
      (fun j => rowStepQ p P ((List.ofFn R).get j) (List.ofFn R) N (List.length_ofFn (f := R)) (G j))))
  rw [hPe, CategoryTheory.Functor.map_comp, Category.assoc]
  erw [ec]
  simp only [Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.caseWithContext,
    Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind, WitnessReadback.extend_eq p d,
    Category.assoc, coprod.desc_comp, CategoryTheory.Functor.map_comp]
  erw [loop]
  have hw := WitnessReadbackTerm.inc_map_whiskerLeft p d ((M).obj P) (labelAppendSplit (M) (List.ofFn R) N)
  erw [← hw, Category.comp_id]
  rfl


include d in
theorem cfg_transport {X X' : Val} (e : X' = X) {K N : LCtx τ} {F : Val}
    (fe : (inc).obj X ⟶ (inc).obj (labelObj (M) (K ++ N)))
    (t : labelObj (M) K ⟶ F) (c : (inc).obj (X ⊗ F) ⟶ (inc).obj (labelObj (M) (K ++ N))) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    (inc).map (eqToHom e) ≫
        Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.caseWithContext (inc)
          (fe ≫ (inc).map (labelAppendSplit (M) K N)) ((inc).map (CartesianMonoidalCategory.snd X (labelObj (M) N)))
          (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.contextualLoop (inc)
            ((inc).map ((𝟙 X) ⊗ₘ t) ≫ c ≫ (inc).map (labelAppendSplit (M) K N))) =
      Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.caseWithContext (inc)
          (((inc).map (eqToHom e) ≫ fe) ≫ (inc).map (labelAppendSplit (M) K N))
          ((inc).map (CartesianMonoidalCategory.snd X' (labelObj (M) N)))
          (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.contextualLoop (inc)
            ((inc).map ((𝟙 X') ⊗ₘ t) ≫ ((inc).map (eqToHom e ▷ F) ≫ c) ≫ (inc).map (labelAppendSplit (M) K N))) := by
  subst e
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, MonoidalCategory.id_whiskerRight]

include d in
/-- A nonempty local CFG witness reads back from its entry and row witnesses,
whatever local label family the witness chose. -/
theorem regionReadback_cfg {Γ : VCtx τ} {L : LCtx τ} {n : Nat} (R : Fin (n + 1) → τ) {e : Region Φ}
    {b : Fin (n + 1) → Region Φ} (he : HasType Γ e (List.ofFn R ++ L))
    (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L))
    {fe : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj (labelObj (M) (List.ofFn R ++ L))}
    {fb : ∀ i, (inc).obj (ctxObj (M) (R i :: Γ)) ⟶ (inc).obj (labelObj (M) (List.ofFn R ++ L))}
    {collective : (inc).obj (ctxObj (M) Γ ⊗ finiteLabelObj (M) R) ⟶ (inc).obj (labelObj (M) (List.ofFn R ++ L))}
    (re : RegionReadback p he fe) (rb : ∀ i, RegionReadback p (hb i) (fb i))
    (restrict : ∀ i, (inc).map ((𝟙 (ctxObj (M) Γ)) ⊗ₘ finiteLabelInject (M) R i) ≫ collective = fb i) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    RegionReadback p (HasType.cfg R he hb)
      (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.caseWithContext (inc)
        (fe ≫ (inc).map (labelAppendSplit (M) (List.ofFn R) L))
        ((inc).map (CartesianMonoidalCategory.snd (ctxObj (M) Γ) (labelObj (M) L)))
        (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.contextualLoop (inc)
          ((inc).map ((𝟙 (ctxObj (M) Γ)) ⊗ₘ labelObjToFinite (M) R) ≫ collective ≫
            (inc).map (labelAppendSplit (M) (List.ofFn R) L)))) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  have eΓ := (WitnessReadback.ctxObj_eq p Γ).symm
  unfold RegionReadback at re rb ⊢
  rw [PackedCfgComposition.pack_cfg p he hb, WitnessReadback.inputRecordIso_inv, Category.assoc,
    ← Category.assoc ((inc).map (eqToHom _)), cfg_transport p d eΓ]
  have hPe : packedBoundArrow S he = ((inc).map (eqToHom eΓ) ≫ fe) ≫ (inc).map (packLabel (M) _) := by
    rw [re, WitnessReadback.inputRecordIso_inv, Category.assoc]
  have restrict' : ∀ i, (inc).map ((𝟙 ((M).obj (packedInputType Γ))) ⊗ₘ finiteLabelInject (M) R i) ≫
      ((inc).map (eqToHom eΓ ▷ finiteLabelObj (M) R) ≫ collective) =
      (inc).map (eqToHom eΓ ▷ (M).obj (R i)) ≫ fb i := by
    intro i
    rw [← restrict i, ← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
      MonoidalCategory.whisker_exchange]
  have hG : ∀ j, packedBoundArrow S (cfgRow_typed hb j) =
      (inc).map ((M).obj (packedInputType Γ) ◁ eqToHom (congrArg (M).obj (cfgRowIndex_get R j))) ≫
        ((inc).map (eqToHom eΓ ▷ (M).obj (R (cfgRowIndex R j))) ≫ fb (cfgRowIndex R j)) ≫
          (inc).map (packLabel (M) _) := by
    intro j
    have key : ∀ (Z : τ) (hZ : Z = R (cfgRowIndex R j))
        (h : HasType (Z :: Γ) (b (cfgRowIndex R j)) (List.ofFn R ++ L)),
        packedBoundArrow S h =
          (inc).map ((M).obj (packedInputType Γ) ◁ eqToHom (congrArg (M).obj hZ)) ≫
            ((inc).map (eqToHom eΓ ▷ (M).obj (R (cfgRowIndex R j))) ≫ fb (cfgRowIndex R j)) ≫
              (inc).map (packLabel (M) _) := by
      intro Z hZ h
      subst hZ
      rw [rb, WitnessReadback.inputRecordIso_inv]
      simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, CategoryTheory.Functor.map_id, Category.id_comp,
        MonoidalCategory.eqToHom_whiskerRight, eqToHom_map, Category.assoc]
    exact key _ (cfgRowIndex_get R j) _
  have h := cfg_core p d (packedInputType Γ) R L _ (fun i => (inc).map (eqToHom eΓ ▷ (M).obj (R i)) ≫ fb i) _
    restrict' (packedBoundArrow S he) hPe (fun j => packedBoundArrow S (cfgRow_typed hb j)) hG
  simp only [Category.assoc] at h ⊢
  exact h

variable (includeSum : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Step Δ r s K → p.Eqv Δ r s K)
  (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)
  (includeLet₂Return : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Step Δ r s K → p.Eqv Δ r s K)
  (includePair : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
    Paper.WithPairReturns.Step Δ r s K → p.Eqv Δ r s K)
  (includeCaseBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
    Paper.WithCaseBind.Step Δ r s K → p.Eqv Δ r s K)

include d includeSum includeBind includeLet₂Return includePair includeCaseBind in
/-- Every exact region witness of the chosen model reads back, at every
capture and ordered exit list, by induction on the witness. -/
theorem regionReadback_region {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} {hr : HasType Γ r L}
    {f : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj (labelObj (M) L)} :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    letI := instructions p
    RegionDenotes (inc) (M) hr f → RegionReadback p hr f := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  let := instructions p
  intro df
  induction df with
  | br dt =>
    exact WitnessReadbackTerm.regionReadback_br p d _ (by assumption)
      (WitnessReadbackTerm.regionReadback_term p d includeSum includeBind includeLet₂Return includePair
        includeCaseBind dt)
  | case de _ _ ihl ihr =>
    exact WitnessReadbackTerm.regionReadback_case p d includeCaseBind (by assumption) _ _
      (WitnessReadbackTerm.regionReadback_term p d includeSum includeBind includeLet₂Return includePair
        includeCaseBind de) ihl ihr
  | let₁ da _ ihb =>
    exact WitnessReadback.regionReadback_let₁ p d (by assumption) _
      (WitnessReadbackTerm.regionReadback_term p d includeSum includeBind includeLet₂Return includePair
        includeCaseBind da) ihb
  | let₂ da _ ihb =>
    exact WitnessReadback.regionReadback_let₂ p d includeBind (by assumption) _
      (WitnessReadbackTerm.regionReadback_term p d includeSum includeBind includeLet₂Return includePair
        includeCaseBind da) ihb
  | cfgZero he hb _ ih =>
    exact WitnessReadbackTerm.regionReadback_of_eqv p he (PackedLetComposition.toLeast p
      (.paper (.cfgEta (.native (.base (.entry (.cfgZero he _))))))) ih
  | cfg he hb _ _ dc ihe ihb => exact regionReadback_cfg p d _ he hb ihe ihb dc.restrict

include d includeSum includeBind includeLet₂Return includePair includeCaseBind in
/-- The chosen model is region-typing coherent at arbitrary type formers. -/
theorem regionTypingCoherent :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    letI := instructions p
    RegionTypingCoherent (Φ := Φ) (inc) (M) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  let := instructions p
  exact ⟨fun df dg => WitnessReadback.eq_of_regionReadback p
    (regionReadback_region p d includeSum includeBind includeLet₂Return includePair includeCaseBind df)
    (regionReadback_region p d includeSum includeBind includeLet₂Return includePair includeCaseBind dg)⟩

end Chosen

section BinaryLetReturn

variable (pe₀ : ε)

attribute [local instance] valueCartesian valueHasFiniteCoproducts valueBraided
local instance : Fact (StructuralValues.IncludesUnitEta
    (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.presentation
      (τ := τ) (Φ := Φ) pe₀).Eqv) := ⟨Presentation.includesUnitEta _⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

set_option hygiene false in
local notation "P" => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.presentation (τ := τ) (Φ := Φ) pe₀
set_option hygiene false in
local notation "dP" => PairTermClosure.distributorReturns (τ := τ) (Φ := Φ) pe₀

/-- The chosen model of the final closure is region-typing coherent at
arbitrary type formers. -/
theorem binaryLetReturn_regionTypingCoherent :
    letI := valueDistributive (P) (dP)
    letI := strongElgotOfDistributorReturns (P) (dP)
    letI := instructions (P)
    RegionTypingCoherent (Φ := Φ) (inclusion (P)) (typeModel (P)) :=
  regionTypingCoherent (P) (dP) (fun h => PairTermClosure.of_sum pe₀ h) (fun h => PairTermClosure.of_bind pe₀ h)
    (fun h => PairTermClosure.of_let₂Return pe₀ h) (fun h => PairTermClosure.of_pairReturn pe₀ h)
    (fun h => PairTermClosure.of_caseBind pe₀ h)

/-- Every exact region witness of the final closure's chosen model reads back. -/
theorem binaryLetReturn_regionReadback {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} {hr : HasType Γ r L}
    {f : (inclusion (P)).obj (ctxObj (typeModel (P)) Γ) ⟶ (inclusion (P)).obj (labelObj (typeModel (P)) L)} :
    letI := valueDistributive (P) (dP)
    letI := strongElgotOfDistributorReturns (P) (dP)
    letI := instructions (P)
    RegionDenotes (inclusion (P)) (typeModel (P)) hr f → RegionReadback (P) hr f :=
  regionReadback_region (P) (dP) (fun h => PairTermClosure.of_sum pe₀ h) (fun h => PairTermClosure.of_bind pe₀ h)
    (fun h => PairTermClosure.of_let₂Return pe₀ h) (fun h => PairTermClosure.of_pairReturn pe₀ h)
    (fun h => PairTermClosure.of_caseBind pe₀ h)

end BinaryLetReturn

section ExactValidity

variable {T : Type 1} [TypeFormers T] {Ψ : Type} [HasTy Ψ T] {ε' : Type w} [HasEff Ψ ε'] (pe₁ : ε')
  {Γ : VCtx T} {L : LCtx T} {r s : Region Ψ}

attribute [local instance] valueCartesian valueHasFiniteCoproducts valueBraided
local instance : Fact (StructuralValues.IncludesUnitEta
    (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.presentation
      (τ := T) (Φ := Ψ) pe₁).Eqv) := ⟨Presentation.includesUnitEta _⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

set_option hygiene false in
local notation "P₁" => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.presentation (τ := T) (Φ := Ψ) pe₁
set_option hygiene false in
local notation "dP₁" => PairTermClosure.distributorReturns (τ := T) (Φ := Ψ) pe₁

/-- Completeness of the final closure for the unchanged `Valid` at arbitrary
type formers, with exact inputs and ordered exits. -/
theorem eqv_iff_valid (hr : HasType Γ r L) (hs : HasType Γ s L) :
    Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv pe₁ Γ r s L ↔ Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid hr hs := by
  refine ⟨fun h => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.valid_of_eqv pe₁ h hr hs, fun h => ?_⟩
  let := valueDistributive (P₁) (dP₁)
  let := strongElgotOfDistributorReturns (P₁) (dP₁)
  let := instructions (P₁)
  have coh := binaryLetReturn_regionTypingCoherent (τ := T) (Φ := Ψ) pe₁
  have e := Values.Presented.denote_eq_of_valid (P₁) (dP₁) coh hr hs h
  have rr := binaryLetReturn_regionReadback (τ := T) (Φ := Ψ) pe₁ (denoteRegion_spec _ _ hr)
  have rs := binaryLetReturn_regionReadback (τ := T) (Φ := Ψ) pe₁ (denoteRegion_spec _ _ hs)
  unfold RegionReadback at rr rs
  apply (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack_eq_iff pe₁ hr hs).1
  change packedBoundArrow _ hr = packedBoundArrow _ hs
  rw [rr, rs, e]

end ExactValidity

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCfg
