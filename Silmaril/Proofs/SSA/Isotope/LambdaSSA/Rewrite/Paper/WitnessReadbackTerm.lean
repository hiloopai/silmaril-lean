module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadback
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairTermClosure
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenDistributor
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Coproducts.Distributive.Thms

/-! # Per-witness readback of returned terms and branches in a chosen model -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackTerm

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
  hiding Eqv pack_eq_iff
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback (RegionReadback)
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (extend duplicate)
open WitnessReadback (ctxObj_eq inputRecordIso_inv)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe) (d : DistributorReturns p)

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

/-- Binding a computation and continuing from the newest value alone is composition. -/
theorem bind_snd {E X Z : Val} (f : (inc).obj E ⟶ (inc).obj X) (h : (inc).obj X ⟶ (inc).obj Z) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind (inc) f
      ((inc).map (CartesianMonoidalCategory.snd E X) ≫ h) = f ≫ h := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  have := centralUnit p d
  simp only [Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind, extend,
    PremonoidalCategory.leftTensor, PremonoidalCategory.id_whiskerRight, Category.id_comp, Category.assoc]
  have hw := FreydCategory.whiskerLeft_snd (inc) E f
  rw [show (Functor.StrongPremonoidal.tensorIso (J := inc) E E).inv ≫ (inc).obj E ◁ f ≫
      (Functor.StrongPremonoidal.tensorIso (J := inc) E X).hom ≫ (inc).map (CartesianMonoidalCategory.snd E X) ≫ h =
      ((inc).map (CartesianMonoidalCategory.snd E E) ≫ f) ≫ h by
    rw [← hw]; simp only [Category.assoc]]
  have hd : (inc).map (duplicate E) ≫ (inc).map (CartesianMonoidalCategory.snd E E) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp]; simp [duplicate]
  rw [← Category.assoc, ← Category.assoc, hd, Category.id_comp]

/-- Readback transports along the presented relation. -/
theorem regionReadback_of_eqv {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ} {hr : HasType Γ r L}
    (hs : HasType Γ s L) (e : S Γ r s L) {f} (h : RegionReadback p hs f) : RegionReadback p hr f := by
  unfold RegionReadback at h ⊢
  rw [(PackedLetComposition.pack_eq_iff p hr hs).2 e]
  exact h

private theorem lookup_zero {Γ : VCtx τ} {A : τ} (h : At (A :: Γ) 0 A) :
    lookup (M) 0 h = CartesianMonoidalCategory.snd _ _ := rfl

theorem inr_coprodIso_inv (A B : τ) :
    (inc).map (coprod.inr ≫ ((M).coprodIso A B).inv) = (sumCofan S A B).inr := by
  have h := (Paper.Extension.Singleton.ValueCoproducts.valueSumIsColimit S false (copairPure p) A B).comp_coconePointUniqueUpToIso_inv
    (colimit.isColimit _) ⟨WalkingPair.right⟩
  exact congrArg (inc).map h

/-- The chosen exit injection followed by the ordered exit encoding is the
literal tagged-variable return. -/
theorem inc_map_packedLabelInject : ∀ {L : LCtx τ} {ℓ : Nat} {D : τ} (hi : At L ℓ D),
    (inc).map (packedLabelInject (M) ℓ hi) =
      ofRegion S (ValueBranches.br (L := [packedExitType L]) (ℓ := 0) rfl
        (PackedCaseComposition.packedExitArg_typed hi (.var (i := 0) rfl : Tm.BranchValue [D] (.var 0 : Tm Φ) D)))
  | B :: L, 0, D, h => by
    cases Option.some.inj h
    simp only [packedLabelInject, eqToHom_refl, Category.id_comp]
    rw [WitnessReadback.inl_coprodIso_inv]
    change (projection S).map (Paper.TypeCategory.sumCofan _ _).inl = _
    rw [Paper.TypeCategory.sumCofan_inl]
  | B :: L, ℓ + 1, D, h => by
    simp only [packedLabelInject, CategoryTheory.Functor.map_comp]
    rw [← CategoryTheory.Functor.map_comp, inr_coprodIso_inv, inc_map_packedLabelInject (L := L) h]
    change _ ≫ (projection S).map (Paper.TypeCategory.sumCofan _ _).inr = _
    rw [Paper.TypeCategory.sumCofan_inr]
    rw [← PackedLetComposition.ofRegion_seq]

theorem snd_transport (Γ : VCtx τ) (Y : τ) :
    (inc).map (inputRecordIso (M) (Y :: Γ)).inv ≫ (inc).map (CartesianMonoidalCategory.snd (ctxObj (M) Γ) ((M).obj Y)) =
      productSnd S (packedInputType Γ) Y := by
  rw [← CategoryTheory.Functor.map_comp, inputRecordIso_inv,
    show eqToHom (ctxObj_eq p (Y :: Γ)).symm = eqToHom (ctxObj_eq p Γ).symm ▷ (M).obj Y by
      rw [MonoidalCategory.eqToHom_whiskerRight], CartesianMonoidalCategory.whiskerRight_snd]
  rfl

theorem fst_transport (Γ : VCtx τ) (Y : τ) :
    (inc).map (inputRecordIso (M) (Y :: Γ)).inv ≫ (inc).map (CartesianMonoidalCategory.fst (ctxObj (M) Γ) ((M).obj Y)) =
      productFst S (packedInputType Γ) Y ≫ (inc).map (inputRecordIso (M) Γ).inv := by
  rw [← CategoryTheory.Functor.map_comp, inputRecordIso_inv, inputRecordIso_inv,
    show eqToHom (ctxObj_eq p (Y :: Γ)).symm = eqToHom (ctxObj_eq p Γ).symm ▷ (M).obj Y by
      rw [MonoidalCategory.eqToHom_whiskerRight], CartesianMonoidalCategory.whiskerRight_fst,
    CategoryTheory.Functor.map_comp]
  rfl

/-- A region reading only the newest capture reads back when its chosen
arrow on that capture encodes to the tagged singleton form. -/
theorem regionReadback_head {Γ : VCtx τ} {L : LCtx τ} {Y : τ} {q : Region Φ} (hq : ValueBranches [Y] q L)
    (k : (inc).obj ((M).obj Y) ⟶ (inc).obj (labelObj (M) L))
    (hk : k ≫ (inc).map (packLabel (M) L) = ofRegion S hq.packExits) :
    RegionReadback p (PackedSumComposition.headExits_typed (Γ := Γ) hq.hasType)
      ((inc).map (CartesianMonoidalCategory.snd (ctxObj (M) Γ) ((M).obj Y)) ≫ k) := by
  unfold RegionReadback
  rw [PackedSumComposition.pack_headExits p hq, ← hk, ← snd_transport p Γ Y]
  simp only [Category.assoc]

include d in
/-- Branching to an arbitrary exit reads back from the returned argument. -/
theorem regionReadback_br {Γ : VCtx τ} {L : LCtx τ} {ℓ : Nat} {D : τ} {a : Tm Φ}
    (hi : At L ℓ D) (ha : Tm.HasType Γ a D) {fa : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj D)}
    (ra : RegionReadback p (HasType.br (L := [D]) (ℓ := 0) rfl ha) (fa ≫ (inc).map (labelInject (M) 0 rfl))) :
    RegionReadback p (HasType.br hi ha) (fa ≫ (inc).map (labelInject (M) ℓ hi)) := by
  have hq : ValueBranches [D] (.br ℓ (.var 0) : Region Φ) L := .br hi (.var (i := 0) rfl)
  have hs : HasType Γ (.let₁ a (.br ℓ (.var 0)) : Region Φ) L :=
    .let₁ ha (PackedSumComposition.headExits_typed hq.hasType)
  refine regionReadback_of_eqv p hs (PackedLetComposition.toLeast p (PackedLetComposition.bound p (HasType.br hi ha))) ?_
  have hk : (inc).map (labelInject (M) ℓ hi) ≫ (inc).map (packLabel (M) L) = ofRegion S hq.packExits := by
    rw [← CategoryTheory.Functor.map_comp, labelInject_packLabel, inc_map_packedLabelInject p hi]
    congr 1
    exact congrArg (Region.br 0) (PackedCaseComposition.packedExitArg_var_subst ℓ).symm
  have rr := regionReadback_head p (Γ := Γ) hq _ hk
  have h := WitnessReadback.regionReadback_let₁ p d ha _ ra rr
  rwa [bind_snd p d] at h

theorem labelInject_zero_packLabel (Y : τ) (hq : ValueBranches [Y] (.br 0 (.var 0) : Region Φ) [Y]) :
    (inc).map (labelInject (M) 0 (show At [Y] 0 Y from rfl)) ≫ (inc).map (packLabel (M) [Y]) =
      ofRegion S hq.packExits := by
  rw [← CategoryTheory.Functor.map_comp, labelInject_packLabel, inc_map_packedLabelInject p]

/-- A returned variable reads back to its chosen projection. -/
theorem regionReadback_var : ∀ {Γ : VCtx τ} {i : Nat} {A : τ} (h : At Γ i A),
    RegionReadback p (HasType.br (L := [A]) (ℓ := 0) rfl (.var h))
      ((inc).map (lookup (M) i h) ≫ (inc).map (labelInject (M) 0 rfl))
  | Y :: Γ, 0, A, h => by
    cases Option.some.inj h
    have hq : ValueBranches [Y] (.br 0 (.var 0) : Region Φ) [Y] := .br rfl (.var (i := 0) rfl)
    exact regionReadback_head p (Γ := Γ) hq _ (labelInject_zero_packLabel p Y hq)
  | Y :: Γ, i + 1, A, h => by
    have ih := regionReadback_var (Γ := Γ) (i := i) h
    unfold RegionReadback at ih ⊢
    have hw := PackedLetComposition.pack_weaken p Y (HasType.br (L := [A]) (ℓ := 0) rfl (.var (Γ := Γ) (i := i) h))
    refine hw.trans ?_
    rw [ih, ← Category.assoc, ← fst_transport p Γ Y]
    change _ = _ ≫ ((inc).map (CartesianMonoidalCategory.fst _ _ ≫ lookup (M) i h) ≫ _) ≫ _
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (bind) in
theorem bind_comp {E X Y Z : Val} (f : (inc).obj E ⟶ (inc).obj X) (g : (inc).obj (E ⊗ X) ⟶ (inc).obj Y)
    (k : (inc).obj Y ⟶ (inc).obj Z) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    bind (inc) f (g ≫ k) = bind (inc) f g ≫ k := by
  simp only [Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind, Category.assoc]

include d in
/-- The return of `b` bound once, at any capture, reads back from the return of `b`. -/
theorem regionReadback_bound {Γ : VCtx τ} {D : τ} {b : Tm Φ} (hb : Tm.HasType Γ b D)
    {fb : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj D)}
    (rb : RegionReadback p (HasType.br (L := [D]) (ℓ := 0) rfl hb) (fb ≫ (inc).map (labelInject (M) 0 rfl))) :
    RegionReadback p (HasType.let₁ hb (.br (L := [D]) (ℓ := 0) rfl (.var (i := 0) rfl)))
      (fb ≫ (inc).map (labelInject (M) 0 rfl)) := by
  have h := WitnessReadback.regionReadback_let₁ p d hb (.br (L := [D]) (ℓ := 0) rfl (.var (i := 0) rfl)) rb
    (regionReadback_var p (Γ := D :: Γ) (i := 0) (A := D) rfl)
  rwa [lookup_zero, bind_snd p d] at h

include d in
/-- A call on a computed operand reads back from the operand's return. -/
theorem regionReadback_op {Γ : VCtx τ} {a : Tm Φ} (q : Φ) (ha : Tm.HasType Γ a (instrSrc (τ := τ) q))
    {fa : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj (instrSrc (τ := τ) q))}
    (ra : RegionReadback p (HasType.br (L := [instrSrc (τ := τ) q]) (ℓ := 0) rfl ha) (fa ≫ (inc).map (labelInject (M) 0 rfl))) :
    letI := instructions p
    RegionReadback p (HasType.br (L := [instrTrg (τ := τ) q]) (ℓ := 0) rfl (.op (f := q) ha))
      ((fa ≫ InstructionModel.denote q) ≫ (inc).map (labelInject (M) 0 rfl)) := by
  let := instructions p
  have hq : ValueBranches [instrSrc (τ := τ) q] (.let₁ (.op q (.var 0)) (.br 0 (.var 0)) : Region Φ) [instrTrg (τ := τ) q] :=
    Paper.UnaryReturn.returnOnce_valueBranches (.op (f := q) (.var (i := 0) rfl))
  have inner : HasType (instrSrc (τ := τ) q :: Γ) (.let₁ (.op q (.var 0)) (.br 0 (.var 0)) : Region Φ) [instrTrg (τ := τ) q] :=
    PackedSumComposition.headExits_typed hq.hasType
  have hs : HasType Γ (.let₁ a (.let₁ (.op q (.var 0)) (.br 0 (.var 0))) : Region Φ) [instrTrg (τ := τ) q] := .let₁ ha inner
  refine regionReadback_of_eqv p hs (PackedTermGeneration.returned p (.op (f := q) ha) hs
    (PackedTermGeneration.of_administrative p
      (Paper.WithAdministrativeReturns.let₁_op pe q ha (.br rfl (.var (i := 0) rfl))))) ?_
  have hk : ((projection S).map (Paper.TypeCategory.primitiveReturn q) ≫ (inc).map (labelInject (M) 0 rfl)) ≫
      (inc).map (packLabel (M) [instrTrg (τ := τ) q]) = ofRegion S hq.packExits := by
    rw [Category.assoc, labelInject_zero_packLabel p (instrTrg (τ := τ) q) (.br rfl (.var (i := 0) rfl)),
      show (projection S).map (Paper.TypeCategory.primitiveReturn q) = ofRegion S hq from rfl,
      ← PackedLetComposition.ofRegion_seq]
  have rr := regionReadback_head p (Γ := Γ) hq _ hk
  have h := WitnessReadback.regionReadback_let₁ p d ha inner ra rr
  rw [bind_snd p d, ← Category.assoc] at h
  exact h

include d in
/-- A term-level unary let reads back from the returns of its two subterms. -/
theorem regionReadback_let₁Term {Γ : VCtx τ} {A D : τ} {a b : Tm Φ} (ha : Tm.HasType Γ a A)
    (hb : Tm.HasType (A :: Γ) b D)
    {fa : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj A)}
    {fb : (inc).obj (ctxObj (M) (A :: Γ)) ⟶ (inc).obj ((M).obj D)}
    (ra : RegionReadback p (HasType.br (L := [A]) (ℓ := 0) rfl ha) (fa ≫ (inc).map (labelInject (M) 0 rfl)))
    (rb : RegionReadback p (HasType.br (L := [D]) (ℓ := 0) rfl hb) (fb ≫ (inc).map (labelInject (M) 0 rfl))) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    RegionReadback p (HasType.br (L := [D]) (ℓ := 0) rfl (.let₁ ha hb))
      (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind (inc) fa fb ≫
        (inc).map (labelInject (M) 0 rfl)) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  have inner : HasType (A :: Γ) (.let₁ b (.br 0 (.var 0)) : Region Φ) [D] := .let₁ hb (.br rfl (.var (i := 0) rfl))
  refine regionReadback_of_eqv p (.let₁ ha inner) (PackedTermGeneration.returned p (.let₁ ha hb) (.let₁ ha inner)
    (PackedTermGeneration.of_administrative p
      (Paper.WithAdministrativeReturns.let₁_let₁ pe ha hb (.br rfl (.var (i := 0) rfl))))) ?_
  have h := WitnessReadback.regionReadback_let₁ p d ha inner ra (regionReadback_bound p d hb rb)
  rwa [bind_comp p d] at h

variable (includeSum : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Step Δ r s K → p.Eqv Δ r s K)
  (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)
  (includeLet₂Return : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Step Δ r s K → p.Eqv Δ r s K)

include d includeBind includeLet₂Return in
/-- A term-level binary let reads back at any product decomposition of its scrutinee. -/
theorem regionReadback_let₂Term {Γ : VCtx τ} {A B D : τ} {a b : Tm Φ} (ha : Tm.HasType Γ a (Silmaril.product A B))
    (hb : Tm.HasType (B :: A :: Γ) b D)
    {fa : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj (Silmaril.product A B))}
    {fb : (inc).obj (ctxObj (M) (B :: A :: Γ)) ⟶ (inc).obj ((M).obj D)}
    (ra : RegionReadback p (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl ha)
      (fa ≫ (inc).map (labelInject (M) 0 rfl)))
    (rb : RegionReadback p (HasType.br (L := [D]) (ℓ := 0) rfl hb) (fb ≫ (inc).map (labelInject (M) 0 rfl))) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    RegionReadback p (HasType.br (L := [D]) (ℓ := 0) rfl (.let₂ ha hb))
      (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind (inc) fa
        ((inc).map ((𝟙 _) ⊗ₘ ((M).productIso A B).hom) ≫ (inc).map (ctxPairIso (M) Γ A B).hom ≫ fb) ≫
          (inc).map (labelInject (M) 0 rfl)) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  have inner : HasType (B :: A :: Γ) (.let₁ b (.br 0 (.var 0)) : Region Φ) [D] := .let₁ hb (.br rfl (.var (i := 0) rfl))
  refine regionReadback_of_eqv p (.let₂ ha inner) (PackedTermGeneration.returned p (.let₂ ha hb) (.let₂ ha inner)
    (includeLet₂Return (.fuse rfl ha hb))) ?_
  have h := WitnessReadback.regionReadback_let₂ p d includeBind ha inner ra (regionReadback_bound p d hb rb)
  rw [← bind_comp p d]
  simpa only [Category.assoc] using h

include d includeSum in
/-- A computed left injection reads back from its payload's return. -/
theorem regionReadback_inl {Γ : VCtx τ} {A B : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A)
    {fa : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj A)}
    (ra : RegionReadback p (HasType.br (L := [A]) (ℓ := 0) rfl ha) (fa ≫ (inc).map (labelInject (M) 0 rfl))) :
    RegionReadback p (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl (.inl ha))
      ((fa ≫ (inc).map (coprod.inl ≫ ((M).coprodIso A B).inv)) ≫ (inc).map (labelInject (M) 0 rfl)) := by
  have hq : ValueBranches [A] (.br 0 (.inl (.var 0)) : Region Φ) [Silmaril.coprod A B] :=
    .br rfl (.inl (.var (i := 0) rfl))
  have hs : HasType Γ (.let₁ a (.br 0 (.inl (.var 0))) : Region Φ) [Silmaril.coprod A B] :=
    .let₁ ha (PackedSumComposition.headExits_typed hq.hasType)
  refine regionReadback_of_eqv p hs (PackedLetComposition.toLeast p
    ((PackedLetComposition.bound p (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl (.inl ha))).trans
      (.extra (.let₁ (.inl ha) (.br rfl (.var (i := 0) rfl))) hs (Or.inr (includeSum (.inl rfl ha)))))) ?_
  have hk : ((inc).map (coprod.inl ≫ ((M).coprodIso A B).inv) ≫ (inc).map (labelInject (M) 0 rfl)) ≫
      (inc).map (packLabel (M) [Silmaril.coprod A B]) = ofRegion S hq.packExits := by
    rw [Category.assoc, labelInject_zero_packLabel p (Silmaril.coprod A B) (.br rfl (.var (i := 0) rfl)),
      WitnessReadback.inl_coprodIso_inv]
    change (projection S).map (Paper.TypeCategory.sumCofan _ _).inl ≫ _ = _
    rw [Paper.TypeCategory.sumCofan_inl, ← PackedLetComposition.ofRegion_seq]
  have h := WitnessReadback.regionReadback_let₁ p d ha _ ra (regionReadback_head p (Γ := Γ) hq _ hk)
  rw [bind_snd p d, ← Category.assoc] at h
  exact h

include d includeSum in
/-- A computed right injection reads back from its payload's return. -/
theorem regionReadback_inr {Γ : VCtx τ} {A B : τ} {b : Tm Φ} (hb : Tm.HasType Γ b B)
    {fb : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj B)}
    (rb : RegionReadback p (HasType.br (L := [B]) (ℓ := 0) rfl hb) (fb ≫ (inc).map (labelInject (M) 0 rfl))) :
    RegionReadback p (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl (.inr hb))
      ((fb ≫ (inc).map (coprod.inr ≫ ((M).coprodIso A B).inv)) ≫ (inc).map (labelInject (M) 0 rfl)) := by
  have hq : ValueBranches [B] (.br 0 (.inr (.var 0)) : Region Φ) [Silmaril.coprod A B] :=
    .br rfl (.inr (.var (i := 0) rfl))
  have hs : HasType Γ (.let₁ b (.br 0 (.inr (.var 0))) : Region Φ) [Silmaril.coprod A B] :=
    .let₁ hb (PackedSumComposition.headExits_typed hq.hasType)
  refine regionReadback_of_eqv p hs (PackedLetComposition.toLeast p
    ((PackedLetComposition.bound p (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl (.inr hb))).trans
      (.extra (.let₁ (.inr hb) (.br rfl (.var (i := 0) rfl))) hs (Or.inr (includeSum (.inr rfl hb)))))) ?_
  have hk : ((inc).map (coprod.inr ≫ ((M).coprodIso A B).inv) ≫ (inc).map (labelInject (M) 0 rfl)) ≫
      (inc).map (packLabel (M) [Silmaril.coprod A B]) = ofRegion S hq.packExits := by
    rw [Category.assoc, labelInject_zero_packLabel p (Silmaril.coprod A B) (.br rfl (.var (i := 0) rfl)),
      inr_coprodIso_inv]
    change (projection S).map (Paper.TypeCategory.sumCofan _ _).inr ≫ _ = _
    rw [Paper.TypeCategory.sumCofan_inr, ← PackedLetComposition.ofRegion_seq]
  have h := WitnessReadback.regionReadback_let₁ p d hb _ rb (regionReadback_head p (Γ := Γ) hq _ hk)
  rw [bind_snd p d, ← Category.assoc] at h
  exact h

include d includeSum in
/-- Empty elimination reads back from its operand's return. -/
theorem regionReadback_abort {Γ : VCtx τ} {A : τ} {a : Tm Φ} (ha : Tm.HasType Γ a Silmaril.empty)
    {fa : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj Silmaril.empty)}
    (ra : RegionReadback p (HasType.br (L := [Silmaril.empty]) (ℓ := 0) rfl ha)
      (fa ≫ (inc).map (labelInject (M) 0 rfl))) :
    RegionReadback p (HasType.br (L := [A]) (ℓ := 0) rfl (.abort ha))
      ((fa ≫ (inc).map ((M).emptyIsInitial.to ((M).obj A))) ≫ (inc).map (labelInject (M) 0 rfl)) := by
  have hq : ValueBranches [Silmaril.empty] (.let₁ (.abort (.var 0)) (.br 0 (.var 0)) : Region Φ) [A] :=
    .let₁ (.abort (.var (i := 0) rfl)) (.br rfl (.var (i := 0) rfl))
  have hs : HasType Γ (.let₁ a (.let₁ (.abort (.var 0)) (.br 0 (.var 0))) : Region Φ) [A] :=
    .let₁ ha (PackedSumComposition.headExits_typed hq.hasType)
  refine regionReadback_of_eqv p hs (PackedLetComposition.toLeast p
    ((PackedLetComposition.bound p (HasType.br (L := [A]) (ℓ := 0) rfl (.abort ha))).trans
      (.extra (.let₁ (.abort ha) (.br rfl (.var (i := 0) rfl))) hs (Or.inr (includeSum (.abort rfl ha)))))) ?_
  have hk : ((inc).map ((M).emptyIsInitial.to ((M).obj A)) ≫ (inc).map (labelInject (M) 0 rfl)) ≫
      (inc).map (packLabel (M) [A]) = ofRegion S hq.packExits :=
    (Paper.Extension.Singleton.emptyIsInitial S).hom_ext _ _
  have h := WitnessReadback.regionReadback_let₁ p d ha _ ra (regionReadback_head p (Γ := Γ) hq _ hk)
  rw [bind_snd p d, ← Category.assoc] at h
  exact h

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure (unpacked) in
open PackedLetComposition in
/-- The packed return of `unit` is the literal tagged unit. -/
theorem pack_unit {Γ : VCtx τ} :
    packedBoundArrow S (HasType.br (L := [Silmaril.unit]) (ℓ := 0) rfl (.unit (Γ := Γ)) :
      HasType Γ (.br 0 .unit : Region Φ) [Silmaril.unit]) =
      ofRegion S (ValueBranches.br (L := [packedExitType [(Silmaril.unit : τ)]]) (ℓ := 0) rfl
        (.inl .unit : Tm.BranchValue [packedInputType Γ] (.inl .unit : Tm Φ) (packedExitType [(Silmaril.unit : τ)]))) := by
  have hv : Tm.BranchValue [packedInputType Γ] (.inl .unit : Tm Φ) (packedExitType [(Silmaril.unit : τ)]) :=
    .inl .unit
  have hq : ValueBranches [packedInputType Γ] (.br 0 (.inl .unit) : Region Φ) [packedExitType [(Silmaril.unit : τ)]] :=
    .br rfl hv
  have hUx : HasType [packedExitType [(Silmaril.unit : τ)]] (unpackExits [(Silmaril.unit : τ)] : Region Φ)
      [Silmaril.unit] := unpackExits_hasType [] [Silmaril.unit]
  have hθ : Tm.Subst.HasType [packedExitType [(Silmaril.unit : τ)]] Γ (fun _ => (.inl .unit : Tm Φ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact .inl .unit
    | succ i => simp [At] at hi
  have e : unpacked Γ [(Silmaril.unit : τ)] (.br 0 (.inl .unit) : Region Φ) =
      (unpackExits [(Silmaril.unit : τ)] : Region Φ).substVars (fun _ => .inl .unit) := by
    change ((unpackExits [(Silmaril.unit : τ)] : Region Φ).substVars (Tm.singleSubst (.inl .unit))).substVars
      (Tm.singleSubst (packedInputValue Γ)) = _
    rw [Region.substVars_comp, singleton_substVars hUx]
    rfl
  have hr : HasType (Silmaril.empty :: Γ)
      ((((unpackExits ([] : LCtx τ)) : Region Φ).renameLabels Nat.succ).substVars (Tm.liftSubst fun _ => .inl .unit))
      [Silmaril.unit] :=
    ((unpackExits_hasType [packedExitType [(Silmaril.unit : τ)]] ([] : LCtx τ)).renameLabels
      (fun _ _ hi => by simp [At] at hi)).substVars (hθ.lift Silmaril.empty)
  refine PackedLetComposition.pack_eq_of_unpacked p _ hq ?_
  rw [e]
  exact ((Paper.Extension.Eqv.paper (.cfgEta (.native (.base (.caseInl (B := Silmaril.empty) .unit
    (.br rfl (.var (i := 0) rfl)) hr))))).trans
    (.paper (.cfgEta (.native (.letValue .unit (.br (L := [Silmaril.unit]) rfl (.var (i := 0) rfl))))))).symm

/-- Returning `unit` reads back to the chosen terminal map. -/
theorem regionReadback_unit {Γ : VCtx τ} :
    RegionReadback p (HasType.br (L := [Silmaril.unit]) (ℓ := 0) rfl (.unit (Γ := Γ)) :
      HasType Γ (.br 0 .unit : Region Φ) [Silmaril.unit])
      ((inc).map (CartesianMonoidalCategory.toUnit (ctxObj (M) Γ) ≫ (M).unitIso.inv) ≫
        (inc).map (labelInject (M) 0 rfl)) := by
  unfold RegionReadback
  rw [pack_unit p]
  simp only [Category.assoc]
  rw [labelInject_zero_packLabel p Silmaril.unit (.br rfl (.var (i := 0) rfl)), ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, inputRecordIso_inv, show (M).unitIso.inv = 𝟙 _ from rfl, Category.comp_id,
    CartesianMonoidalCategory.comp_toUnit]
  erw [ChosenGeneratedReadback.inclusion_map_toUnit p (packedInputType Γ)]
  have h1 : ValueBranches [packedInputType Γ] (.br 0 .unit : Region Φ) [Silmaril.unit] := .br rfl .unit
  have h0 : ValueBranches [(Silmaril.unit : τ)] (.br 0 (.var 0) : Region Φ) [(Silmaril.unit : τ)] :=
    .br rfl (.var (i := 0) rfl)
  have h2 := h0.packExits
  change _ = ofRegion S h1 ≫ ofRegion S h2
  rw [← PackedLetComposition.ofRegion_seq p h1 h2]

include d in
theorem inc_map_whiskerRight {X Y : Val} (f : X ⟶ Y) (Z : Val) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    (inc).map (f ▷ Z) = (whiskerRightFunctor S ((inc).obj Z)).map ((inc).map f) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  obtain ⟨h, eq⟩ := sharedTensor p d X Z
  obtain ⟨h', eq'⟩ := sharedTensor p d Y Z
  have n := Functor.StrongPremonoidal.tensor_naturality_left (J := inc) f Z
  rw [eq, eq'] at n
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp] at n
  exact n.symm

theorem newestPair_lift {X X' : Val} (e : X' = X) (A B : Val) :
    (eqToHom e ▷ A) ▷ B ≫ CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst (X ⊗ A) B ≫ CartesianMonoidalCategory.snd X A)
      (CartesianMonoidalCategory.snd (X ⊗ A) B) = CartesianMonoidalCategory.snd X' A ▷ B := by
  subst e
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

include d in
/-- Returning the two newest captures reads back to the chosen pairing. -/
theorem regionReadback_newestPair (Γ : VCtx τ) (A B : τ) :
    RegionReadback p (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl
        (.pair (.var (Γ := B :: A :: Γ) (i := 1) rfl) (.var (i := 0) rfl)))
      (((inc).map (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst (ctxObj (M) (A :: Γ)) ((M).obj B) ≫
            CartesianMonoidalCategory.snd (ctxObj (M) Γ) ((M).obj A))
          (CartesianMonoidalCategory.snd (ctxObj (M) (A :: Γ)) ((M).obj B))) ≫
        (inc).map ((M).productIso A B).inv) ≫ (inc).map (labelInject (M) 0 rfl)) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  unfold RegionReadback
  rw [PackedLetComposition.pack_newestPair p A B]
  have hv : (inputRecordIso (M) (B :: A :: Γ)).inv ≫ CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst (ctxObj (M) (A :: Γ)) ((M).obj B) ≫
        CartesianMonoidalCategory.snd (ctxObj (M) Γ) ((M).obj A))
      (CartesianMonoidalCategory.snd (ctxObj (M) (A :: Γ)) ((M).obj B)) ≫ ((M).productIso A B).inv =
      CartesianMonoidalCategory.snd ((M).obj (packedInputType Γ)) ((M).obj A) ▷ (M).obj B := by
    rw [inputRecordIso_inv, show eqToHom (ctxObj_eq p (B :: A :: Γ)).symm =
      (eqToHom (ctxObj_eq p Γ).symm ▷ (M).obj A) ▷ (M).obj B by
        rw [MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.eqToHom_whiskerRight]]
    change _ ≫ _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact newestPair_lift p (ctxObj_eq p Γ).symm ((M).obj A) ((M).obj B)
  have hk := labelInject_zero_packLabel p (Silmaril.product A B) (.br rfl (.var (i := 0) rfl))
  have e : (inc).map (inputRecordIso (M) (B :: A :: Γ)).inv ≫ (((inc).map (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst (ctxObj (M) (A :: Γ)) ((M).obj B) ≫
            CartesianMonoidalCategory.snd (ctxObj (M) Γ) ((M).obj A))
          (CartesianMonoidalCategory.snd (ctxObj (M) (A :: Γ)) ((M).obj B))) ≫
        (inc).map ((M).productIso A B).inv) ≫ (inc).map (labelInject (M) 0 rfl)) ≫
          (inc).map (packLabel (M) [Silmaril.product A B]) =
      (inc).map (CartesianMonoidalCategory.snd ((M).obj (packedInputType Γ)) ((M).obj A) ▷ (M).obj B) ≫
        ((inc).map (labelInject (M) 0 rfl) ≫ (inc).map (packLabel (M) [Silmaril.product A B])) := by
    rw [← hv]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [e, hk, inc_map_whiskerRight p d]
  congr 1
  rw [show (inc).map (CartesianMonoidalCategory.snd ((M).obj (packedInputType Γ)) ((M).obj A)) =
      (projection S).map (Paper.TypeCategory.ofRegion
        (CfgEta.TypeCategory.productSndBranches (Φ := Φ) (packedInputType Γ) A)) from rfl]
  erw [Paper.Extension.Singleton.whiskerRight_map, Paper.TypeCategory.whiskerRight_ofRegion]

theorem regionReadback_weaken {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (A : τ) (hr : HasType Γ r L)
    {f : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj (labelObj (M) L)} (h : RegionReadback p hr f) :
    RegionReadback p (hr.renameVars (Ren.wk Γ A))
      ((inc).map (CartesianMonoidalCategory.fst (ctxObj (M) Γ) ((M).obj A)) ≫ f) := by
  unfold RegionReadback at h ⊢
  rw [PackedLetComposition.pack_weaken p A hr, h, ← Category.assoc, ← fst_transport p Γ A]
  simp only [Category.assoc]

variable (includePair : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
  Paper.WithPairReturns.Step Δ r s K → p.Eqv Δ r s K)

include d includePair in
/-- A computed pair reads back from the returns of its components, evaluated
left to right. -/
theorem regionReadback_pair {Γ : VCtx τ} {a b : Tm Φ} {A B : τ} (ta : Tm.HasType Γ a A) (tb : Tm.HasType Γ b B)
    {fa : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj A)}
    {fb : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj B)}
    (ra : RegionReadback p (HasType.br (L := [A]) (ℓ := 0) rfl ta) (fa ≫ (inc).map (labelInject (M) 0 rfl)))
    (rb : RegionReadback p (HasType.br (L := [B]) (ℓ := 0) rfl tb) (fb ≫ (inc).map (labelInject (M) 0 rfl))) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    RegionReadback p (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl (.pair ta tb))
      ((Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.pair (inc) fa fb ≫
        (inc).map ((M).productIso A B).inv) ≫ (inc).map (labelInject (M) 0 rfl)) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  have tbw := tb.rename (Ren.wk _ A)
  have body : HasType (B :: A :: Γ) (.br 0 (.pair (.var 1) (.var 0)) : Region Φ) [Silmaril.product A B] :=
    .br rfl (.pair (.var (i := 1) rfl) (.var (i := 0) rfl))
  have inner : HasType (A :: Γ) (.let₁ (b.rename Nat.succ) (.br 0 (.pair (.var 1) (.var 0))) : Region Φ)
      [Silmaril.product A B] := .let₁ tbw body
  have hseq : HasType Γ (.let₁ a (.let₁ (b.rename Nat.succ) (.br 0 (.pair (.var 1) (.var 0)))) : Region Φ)
      [Silmaril.product A B] := .let₁ ta inner
  refine regionReadback_of_eqv p hseq (PackedLetComposition.toLeast p
    ((PackedLetComposition.bound p (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl (.pair ta tb))).trans
      (.extra (Paper.UnaryReturn.returnOnce_valueBranches (.pair ta tb)).hasType hseq
        (Or.inr (includePair (.seq ta tb)))))) ?_
  have rbw : RegionReadback p (HasType.br (L := [B]) (ℓ := 0) rfl tbw)
      (((inc).map (CartesianMonoidalCategory.fst (ctxObj (M) Γ) ((M).obj A)) ≫ fb) ≫
        (inc).map (labelInject (M) 0 rfl)) := by
    rw [Category.assoc]
    exact regionReadback_weaken p A (HasType.br (L := [B]) (ℓ := 0) rfl tb) rb
  have h := WitnessReadback.regionReadback_let₁ p d ta inner ra
    (WitnessReadback.regionReadback_let₁ p d tbw body rbw (regionReadback_newestPair p d Γ A B))
  simp only [Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.pair,
    Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.retainedContext, Category.assoc]
  rw [← bind_comp p d, ← bind_comp p d]
  simp only [Category.assoc] at h
  exact h

include d in
theorem inc_map_whiskerLeft (Z : Val) {X Y : Val} (f : X ⟶ Y) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    (inc).map (Z ◁ f) = (whiskerLeftFunctor S ((inc).obj Z)).map ((inc).map f) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  obtain ⟨h, eq⟩ := sharedTensor p d Z X
  obtain ⟨h', eq'⟩ := sharedTensor p d Z Y
  have n := Functor.StrongPremonoidal.tensor_naturality_right (J := inc) Z f
  rw [eq, eq'] at n
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp] at n
  exact n.symm

theorem sumCofan_inl_coprodIso_hom (A B : τ) :
    (sumCofan S A B).inl ≫ (inc).map ((M).coprodIso A B).hom = (inc).map coprod.inl := by
  rw [← WitnessReadback.inl_coprodIso_inv, ← CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]; rfl

theorem sumCofan_inr_coprodIso_hom (A B : τ) :
    (sumCofan S A B).inr ≫ (inc).map ((M).coprodIso A B).hom = (inc).map coprod.inr := by
  rw [← inr_coprodIso_inv, ← CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]; rfl

include d in
theorem distribute_inl (E X Y : Val) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    (inc).map (E ◁ (coprod.inl : X ⟶ X ⨿ Y)) ≫ (inc).map (DistributiveTensor.leftIso E X Y).inv ≫
      Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.splitMapCoprod (inc) (E ⊗ X) (E ⊗ Y) =
        coprod.inl := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  have h : (E ◁ (coprod.inl : X ⟶ X ⨿ Y)) ≫ (DistributiveTensor.leftIso E X Y).inv = coprod.inl := by
    apply (cancel_mono (DistributiveTensor.leftIso E X Y).hom).1
    simp [DistributiveTensor.leftIso]
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h]
  exact map_inl_inv_coprodComparison (inc)

include d in
theorem distribute_inr (E X Y : Val) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    (inc).map (E ◁ (coprod.inr : Y ⟶ X ⨿ Y)) ≫ (inc).map (DistributiveTensor.leftIso E X Y).inv ≫
      Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.splitMapCoprod (inc) (E ⊗ X) (E ⊗ Y) =
        coprod.inr := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  have h : (E ◁ (coprod.inr : Y ⟶ X ⨿ Y)) ≫ (DistributiveTensor.leftIso E X Y).inv = coprod.inr := by
    apply (cancel_mono (DistributiveTensor.leftIso E X Y).hom).1
    simp [DistributiveTensor.leftIso]
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h]
  exact map_inr_inv_coprodComparison (inc)

include d in
/-- The chosen case dispatch on a capture record is the literal distributor
followed by the exact copair of the arms. -/
theorem caseHead (X : Val) (A B : τ) {D : Val}
    (gl : (inc).obj (X ⊗ (M).obj A) ⟶ (inc).obj D) (gr : (inc).obj (X ⊗ (M).obj B) ⟶ (inc).obj D) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    (whiskerLeftFunctor S ((inc).obj X)).map ((inc).map ((M).coprodIso A B).hom) ≫
      (inc).map (DistributiveTensor.leftIso X ((M).obj A) ((M).obj B)).inv ≫
        Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.splitMapCoprod (inc)
          (X ⊗ (M).obj A) (X ⊗ (M).obj B) ≫ coprod.desc gl gr =
      ofRegion S (CfgEta.TypeCategory.Retained.distributorRegion_typed (Φ := Φ) (show τ from X.obj.as) A B) ≫
        ValueCoproducts.exactCopair S gl gr := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  obtain ⟨hl, hr⟩ := (ChosenDistributor.projectedDistributor_eq_iff S (show τ from X.obj.as) A B
    (ofRegion S (CfgEta.TypeCategory.Retained.distributorRegion_typed (Φ := Φ) (show τ from X.obj.as) A B))).1 rfl
  apply BinaryCofan.IsColimit.hom_ext
    (CoproductDistributivity.whiskeredSumIsColimit S (show τ from X.obj.as) A B)
  · change (whiskerLeftFunctor S ((inc).obj X)).map (sumCofan S A B).inl ≫ _ =
      (whiskerLeftFunctor S ((inc).obj X)).map (sumCofan S A B).inl ≫ _
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, sumCofan_inl_coprodIso_hom, ← inc_map_whiskerLeft p d,
      ]
    have hd := distribute_inl p d X ((M).obj A) ((M).obj B)
    erw [reassoc_of% hd, coprod.inl_desc]
    erw [← Category.assoc, hl]
    exact ((sumCofanIsColimit S _ _).fac (BinaryCofan.mk gl gr) ⟨WalkingPair.left⟩).symm
  · change (whiskerLeftFunctor S ((inc).obj X)).map (sumCofan S A B).inr ≫ _ =
      (whiskerLeftFunctor S ((inc).obj X)).map (sumCofan S A B).inr ≫ _
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, sumCofan_inr_coprodIso_hom, ← inc_map_whiskerLeft p d,
      ]
    have hd := distribute_inr p d X ((M).obj A) ((M).obj B)
    erw [reassoc_of% hd, coprod.inr_desc]
    erw [← Category.assoc, hr]
    exact ((sumCofanIsColimit S _ _).fac (BinaryCofan.mk gl gr) ⟨WalkingPair.right⟩).symm

variable (includeCaseBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
  Paper.WithCaseBind.Step Δ r s K → p.Eqv Δ r s K)

include d in
theorem case_transport {X Y : Val} (e : X = Y) (A B : τ) {D : Val}
    (fe : (inc).obj Y ⟶ (inc).obj ((M).obj (Silmaril.coprod A B)))
    (gl : (inc).obj (Y ⊗ (M).obj A) ⟶ (inc).obj D) (gr : (inc).obj (Y ⊗ (M).obj B) ⟶ (inc).obj D) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    diagonalArrow S ((inc).obj X) ≫ (whiskerLeftFunctor S ((inc).obj X)).map ((inc).map (eqToHom e) ≫ fe) ≫
        ofRegion S (CfgEta.TypeCategory.Retained.distributorRegion_typed (Φ := Φ) (show τ from X.obj.as) A B) ≫
          ValueCoproducts.exactCopair S
            ((inc).map (eqToHom (congrArg (fun Z => Z ⊗ (M).obj A) e)) ≫ gl)
            ((inc).map (eqToHom (congrArg (fun Z => Z ⊗ (M).obj B) e)) ≫ gr) =
      (inc).map (eqToHom e) ≫ diagonalArrow S ((inc).obj Y) ≫
        (whiskerLeftFunctor S ((inc).obj Y)).map (fe ≫ (inc).map ((M).coprodIso A B).hom) ≫
          (inc).map (DistributiveTensor.leftIso Y ((M).obj A) ((M).obj B)).inv ≫
            Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.splitMapCoprod (inc)
              (Y ⊗ (M).obj A) (Y ⊗ (M).obj B) ≫ coprod.desc gl gr := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  subst e
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_comp,
    Category.assoc]
  rw [caseHead p d X A B gl gr]
  erw [Category.id_comp, Category.id_comp]

include d includeCaseBind in
/-- A term-level case reads back from its scrutinee and both arms. -/
theorem regionReadback_caseTerm {Γ : VCtx τ} {A B D : τ} {e l r : Tm Φ} (he : Tm.HasType Γ e (Silmaril.coprod A B))
    (hl : Tm.HasType (A :: Γ) l D) (hr : Tm.HasType (B :: Γ) r D)
    {fe : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj (Silmaril.coprod A B))}
    {fl : (inc).obj (ctxObj (M) (A :: Γ)) ⟶ (inc).obj ((M).obj D)}
    {fr : (inc).obj (ctxObj (M) (B :: Γ)) ⟶ (inc).obj ((M).obj D)}
    (re : RegionReadback p (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl he)
      (fe ≫ (inc).map (labelInject (M) 0 rfl)))
    (rl : RegionReadback p (HasType.br (L := [D]) (ℓ := 0) rfl hl) (fl ≫ (inc).map (labelInject (M) 0 rfl)))
    (rr : RegionReadback p (HasType.br (L := [D]) (ℓ := 0) rfl hr) (fr ≫ (inc).map (labelInject (M) 0 rfl))) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    RegionReadback p (HasType.br (L := [D]) (ℓ := 0) rfl (.case he hl hr))
      (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.caseWithContext (inc)
        (fe ≫ (inc).map ((M).coprodIso A B).hom) fl fr ≫ (inc).map (labelInject (M) 0 rfl)) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  have il : HasType (A :: Γ) (.let₁ l (.br 0 (.var 0)) : Region Φ) [D] := .let₁ hl (.br rfl (.var (i := 0) rfl))
  have ir : HasType (B :: Γ) (.let₁ r (.br 0 (.var 0)) : Region Φ) [D] := .let₁ hr (.br rfl (.var (i := 0) rfl))
  refine regionReadback_of_eqv p (.case he il ir) (PackedTermGeneration.returned p (.case he hl hr) (.case he il ir)
    (PackedTermGeneration.of_administrative p
      (Paper.WithAdministrativeReturns.let₁_case pe he hl hr (.br rfl (.var (i := 0) rfl))))) ?_
  have rl' := regionReadback_bound p d hl rl
  have rr' := regionReadback_bound p d hr rr
  unfold RegionReadback at re rl' rr' ⊢
  rw [PackedCaseComposition.pack_case p includeCaseBind he il ir, PackedLetComposition.retain_eq p he,
    PackedLetComposition.packedReturn_eq p he, re, rl', rr']
  have k4 : (inc).map (labelInject (M) 0 rfl) ≫ (inc).map (packLabel (M) [Silmaril.coprod A B]) ≫
      WithInstructionFreeDestructure.LetComposition.untag p (Silmaril.coprod A B) = 𝟙 _ := by
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]; exact WitnessReadback.packLabel_untag p _
  simp only [Category.assoc, k4, Category.comp_id,
    Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.caseWithContext,
    Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind, WitnessReadback.extend_eq p d,
    inputRecordIso_inv, coprod.desc_comp]
  exact case_transport p d (ctxObj_eq p Γ).symm A B fe _ _

include d includeSum includeBind includeLet₂Return includePair includeCaseBind in
/-- Per-witness readback of every returned term, by induction on the exact
term witness. -/
theorem regionReadback_term
    {Γ : VCtx τ} {a : Tm Φ} {A : τ} {ha : Tm.HasType Γ a A}
    {f : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj A)} :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    letI := instructions p
    Denotes (inc) (M) ha f →
      RegionReadback p (HasType.br (L := [A]) (ℓ := 0) rfl ha) (f ≫ (inc).map (labelInject (M) 0 rfl)) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  let := instructions p
  intro df
  induction df with
  | var h => exact regionReadback_var p h
  | op _ iha => exact regionReadback_op p d _ (by assumption) iha
  | let₁ _ _ iha ihb => exact regionReadback_let₁Term p d (by assumption) (by assumption) iha ihb
  | pair _ _ iha ihb => exact regionReadback_pair p d includePair (by assumption) (by assumption) iha ihb
  | unit => exact regionReadback_unit p
  | let₂ _ _ iha ihb =>
    exact regionReadback_let₂Term p d includeBind includeLet₂Return (by assumption) (by assumption) iha ihb
  | inl _ iha => exact regionReadback_inl p d includeSum (by assumption) iha
  | inr _ ihb => exact regionReadback_inr p d includeSum (by assumption) ihb
  | case _ _ _ ihe ihl ihr =>
    exact regionReadback_caseTerm p d includeCaseBind (by assumption) (by assumption) (by assumption) ihe ihl ihr
  | abort _ iha => exact regionReadback_abort p d includeSum (by assumption) iha

include d includeCaseBind in
/-- Region case reads back from its scrutinee and both arms. -/
theorem regionReadback_case {Γ : VCtx τ} {L : LCtx τ} {A B : τ} {e : Tm Φ} {l r : Region Φ}
    (he : Tm.HasType Γ e (Silmaril.coprod A B)) (hl : HasType (A :: Γ) l L) (hr : HasType (B :: Γ) r L)
    {fe : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj ((M).obj (Silmaril.coprod A B))}
    {fl : (inc).obj (ctxObj (M) (A :: Γ)) ⟶ (inc).obj (labelObj (M) L)}
    {fr : (inc).obj (ctxObj (M) (B :: Γ)) ⟶ (inc).obj (labelObj (M) L)}
    (re : RegionReadback p (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl he)
      (fe ≫ (inc).map (labelInject (M) 0 rfl)))
    (rl : RegionReadback p hl fl) (rr : RegionReadback p hr fr) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    RegionReadback p (HasType.case he hl hr)
      (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.caseWithContext (inc)
        (fe ≫ (inc).map ((M).coprodIso A B).hom) fl fr) := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  unfold RegionReadback at re rl rr ⊢
  rw [PackedCaseComposition.pack_case p includeCaseBind he hl hr, PackedLetComposition.retain_eq p he,
    PackedLetComposition.packedReturn_eq p he, re, rl, rr]
  have k4 : (inc).map (labelInject (M) 0 rfl) ≫ (inc).map (packLabel (M) [Silmaril.coprod A B]) ≫
      WithInstructionFreeDestructure.LetComposition.untag p (Silmaril.coprod A B) = 𝟙 _ := by
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]; exact WitnessReadback.packLabel_untag p _
  simp only [Category.assoc, k4, Category.comp_id,
    Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.caseWithContext,
    Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind, WitnessReadback.extend_eq p d,
    inputRecordIso_inv, coprod.desc_comp]
  exact case_transport p d (ctxObj_eq p Γ).symm A B fe _ _

include d includeSum includeBind includeLet₂Return includePair includeCaseBind in
/-- Per-witness readback of every CFG-free region, at every capture and
ordered exit list, by induction on the exact region witness. -/
theorem regionReadback_cfgFree {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} {hr : HasType Γ r L}
    {f : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj (labelObj (M) L)} (hc : Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.CfgFree r) :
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
    exact regionReadback_br p d _ (by assumption)
      (regionReadback_term p d includeSum includeBind includeLet₂Return includePair includeCaseBind dt)
  | case de _ _ ihl ihr =>
    cases hc with
    | case _ cl cr =>
      exact regionReadback_case p d includeCaseBind (by assumption) _ _
        (regionReadback_term p d includeSum includeBind includeLet₂Return includePair includeCaseBind de)
        (ihl cl) (ihr cr)
  | let₁ da _ ihb =>
    cases hc with
    | let₁ _ cb =>
      exact WitnessReadback.regionReadback_let₁ p d (by assumption) _
        (regionReadback_term p d includeSum includeBind includeLet₂Return includePair includeCaseBind da) (ihb cb)
  | let₂ da _ ihb =>
    cases hc with
    | let₂ _ cb =>
      exact WitnessReadback.regionReadback_let₂ p d includeBind (by assumption) _
        (regionReadback_term p d includeSum includeBind includeLet₂Return includePair includeCaseBind da) (ihb cb)
  | cfgZero => cases hc
  | cfg => cases hc

section BinaryLetReturn

variable (pe : ε)

set_option hygiene false in
local notation "P" => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.presentation (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "dP" => PairTermClosure.distributorReturns (τ := τ) (Φ := Φ) pe

/-- Term readback in the chosen model of the final closure. -/
theorem binaryLetReturn_term {Γ : VCtx τ} {a : Tm Φ} {A : τ} {ha : Tm.HasType Γ a A}
    {f : (inclusion (P)).obj (ctxObj (typeModel (P)) Γ) ⟶ (inclusion (P)).obj ((typeModel (P)).obj A)} :
    letI := valueDistributive (P) (dP)
    letI := strongElgotOfDistributorReturns (P) (dP)
    letI := instructions (P)
    Denotes (inclusion (P)) (typeModel (P)) ha f →
      RegionReadback (P) (HasType.br (L := [A]) (ℓ := 0) rfl ha)
        (f ≫ (inclusion (P)).map (labelInject (typeModel (P)) 0 rfl)) :=
  regionReadback_term (P) (dP) (fun h => PairTermClosure.of_sum pe h) (fun h => PairTermClosure.of_bind pe h)
    (fun h => PairTermClosure.of_let₂Return pe h) (fun h => PairTermClosure.of_pairReturn pe h)
    (fun h => PairTermClosure.of_caseBind pe h)

/-- CFG-free region readback in the chosen model of the final closure. -/
theorem binaryLetReturn_cfgFree {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} {hr : HasType Γ r L}
    {f : (inclusion (P)).obj (ctxObj (typeModel (P)) Γ) ⟶ (inclusion (P)).obj (labelObj (typeModel (P)) L)}
    (hc : Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.CfgFree r) :
    letI := valueDistributive (P) (dP)
    letI := strongElgotOfDistributorReturns (P) (dP)
    letI := instructions (P)
    RegionDenotes (inclusion (P)) (typeModel (P)) hr f → RegionReadback (P) hr f :=
  regionReadback_cfgFree (P) (dP) (fun h => PairTermClosure.of_sum pe h) (fun h => PairTermClosure.of_bind pe h)
    (fun h => PairTermClosure.of_let₂Return pe h) (fun h => PairTermClosure.of_pairReturn pe h)
    (fun h => PairTermClosure.of_caseBind pe h) hc

end BinaryLetReturn

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackTerm
