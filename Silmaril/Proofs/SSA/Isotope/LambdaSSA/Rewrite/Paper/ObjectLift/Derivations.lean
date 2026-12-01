module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.ObjectLift.Thms
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ObjectLift.Combinators
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.LabelRenaming.Restriction.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Labels.Thms

/-! # Denotation derivations along the chosen object lift -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.ObjectLift.Derivations

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Semantics.Categorical
open Values.Presented (valueCartesian valueHasFiniteCoproducts valueBraided)

universe w

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

set_option hygiene false in
local notation "P" => presentation (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "S" => Eqv (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "inc₁" => ObjectLift.inclusion (τ := τ) (Φ := Φ) pe

attribute [local instance] uliftCategory valueCartesian valueHasFiniteCoproducts valueBraided
  WithInstructionFreeDestructure.valueDistributive WithInstructionFreeDestructure.strongElgot

local instance : Fact (StructuralValues.IncludesUnitEta S) := ⟨(P).includesUnitEta⟩

attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot

open CategoryTheory.FreydCategory.ObjectLift (cartesian symmetric premonoidal symmetricPremonoidal
  finiteCoproducts monoidalDistributive premonoidalDistributive iteration elgot)

attribute [local instance] cartesian symmetric premonoidal symmetricPremonoidal finiteCoproducts
  monoidalDistributive premonoidalDistributive iteration elgot
attribute [local instance] ObjectLift.strongElgot ObjectLift.instructions Values.Presented.instructions


set_option hygiene false in
local notation "V₀" => Values.Presented.ValueCategory P
set_option hygiene false in
local notation "C₀" => Paper.Extension.Singleton.TypeCategory S
set_option hygiene false in
local notation "inc₀" => Values.Presented.inclusion P
set_option hygiene false in
local notation "M₀" => Values.Presented.typeModel P
set_option hygiene false in
local notation "M₁" => ObjectLift.typeModel (τ := τ) (Φ := Φ) pe

set_option backward.isDefEq.respectTransparency false

open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ObjectLift
open CartesianMonoidalCategory (fst snd lift)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (bind pair caseWithContext contextualLoop)

set_option hygiene false in
local notation "↓ᵥ" => (ULift.downFunctor : ObjectLift.Values₁ (τ := τ) (Φ := Φ) pe ⥤ V₀)

private noncomputable def contextIso (Γ : VCtx τ) : (ctxObj M₁ Γ).down ≅ ctxObj M₀ Γ :=
  eqToIso (ObjectLift.ctxObj_down (Φ := Φ) pe Γ)

private theorem contextIso_cons (Γ : VCtx τ) (A : τ) :
    contextIso pe (A :: Γ) =
      prodIso (Y := (M₁).obj A) (contextIso pe Γ) (Iso.refl ((M₀).obj A)) := by
  change eqToIso _ = prodIso (eqToIso (ObjectLift.ctxObj_down (Φ := Φ) pe Γ))
    (eqToIso (rfl : (M₀).obj A = (M₀).obj A))
  rw [prodIso_eqToIso]

private noncomputable def finiteIso {n : Nat} (R : Fin n → τ) :
    (finiteLabelObj M₁ R).down ≅ finiteLabelObj M₀ R :=
  PreservesCoproduct.iso (ULift.equivalence (C := V₀)).inverse (fun i => (M₁).obj (R i))

private theorem lower_sigma_ι {n : Nat} (F : Fin n → ObjectLift.Values₁ (τ := τ) (Φ := Φ) pe)
    (i : Fin n) :
    (↓ᵥ).map (Sigma.ι F i) ≫ (PreservesCoproduct.iso (ULift.equivalence (C := V₀)).inverse F).hom =
      Sigma.ι (fun j => (F j).down) i := by
  let c := PreservesCoproduct.iso (ULift.equivalence (C := V₀)).inverse F
  apply (cancel_mono c.inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (ι_comp_sigmaComparison (ULift.equivalence (C := V₀)).inverse F i).symm

private theorem comm_finiteLabelInject {n : Nat} (R : Fin n → τ) (i : Fin n) :
    Comm (Iso.refl ((M₀).obj (R i))) (finiteIso pe R) (finiteLabelInject M₁ R i)
      (finiteLabelInject M₀ R i) := by
  change (↓ᵥ).map (Sigma.ι (fun j => (M₁).obj (R j)) i) ≫ (finiteIso pe R).hom =
    𝟙 _ ≫ Sigma.ι (fun j => (M₀).obj (R j)) i
  rw [Category.id_comp]
  exact lower_sigma_ι pe _ i

private theorem comm_labelInject {L : LCtx τ} {i : Nat} {A : τ} (h : At L i A) :
    Comm (Iso.refl ((M₀).obj A)) (ObjectLift.labelObjIso (Φ := Φ) pe L)
      (labelInject M₁ i h) (labelInject M₀ i h) := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h
  let j : Fin L.length := ⟨i, hi⟩
  change L.get j = A at e
  subst A
  have lift_eq : labelInject M₁ i h = Sigma.ι (fun k : Fin L.length => (M₁).obj (L.get k)) j := by
    unfold labelInject
    simp [j]
  have original_eq : labelInject M₀ i h = Sigma.ι (fun k : Fin L.length => (M₀).obj (L.get k)) j := by
    unfold labelInject
    simp [j]
  rw [lift_eq, original_eq]
  change (↓ᵥ).map (Sigma.ι (fun k : Fin L.length => (M₁).obj (L.get k)) j) ≫
    (ObjectLift.labelObjIso (Φ := Φ) pe L).hom = 𝟙 _ ≫ _
  rw [Category.id_comp]
  exact lower_sigma_ι pe _ j

private theorem comm_labels {L : LCtx τ}
    {X : ObjectLift.Values₁ (τ := τ) (Φ := Φ) pe} {Y : V₀} (b : X.down ≅ Y)
    (f : labelObj M₁ L ⟶ X) (g : labelObj M₀ L ⟶ Y)
    (h : ∀ i A (hi : At L i A),
      Comm (Iso.refl ((M₀).obj A)) b (labelInject M₁ i hi ≫ f) (labelInject M₀ i hi ≫ g)) :
    Comm (ObjectLift.labelObjIso (Φ := Φ) pe L) b f g := by
  change (↓ᵥ).map f ≫ b.hom = (ObjectLift.labelObjIso (Φ := Φ) pe L).hom ≫ g
  apply labelHom_ext (M := M₁) (Y := ULift.up Y)
  intro i A hi
  have e := h i A hi
  have l := comm_labelInject (Φ := Φ) pe hi
  change (↓ᵥ).map (labelInject M₁ i hi) ≫ (ObjectLift.labelObjIso (Φ := Φ) pe L).hom =
    𝟙 ((M₀).obj A) ≫ labelInject M₀ i hi at l
  change (↓ᵥ).map (labelInject M₁ i hi) ≫ ((↓ᵥ).map f ≫ b.hom) =
    (↓ᵥ).map (labelInject M₁ i hi) ≫ ((ObjectLift.labelObjIso (Φ := Φ) pe L).hom ≫ g)
  calc
    _ = (↓ᵥ).map (labelInject M₁ i hi ≫ f) ≫ b.hom := by
      rw [Functor.map_comp, Category.assoc]
    _ = 𝟙 ((M₀).obj A) ≫ (labelInject M₀ i hi ≫ g) := e
    _ = _ := by
      rw [← Category.assoc ((↓ᵥ).map (labelInject M₁ i hi)), l, Category.assoc]

private theorem comm_labelAppendSplit {n : Nat} (R : Fin n → τ) (L : LCtx τ) :
    Comm (ObjectLift.labelObjIso (Φ := Φ) pe (List.ofFn R ++ L))
      (sumIso (ObjectLift.labelObjIso (Φ := Φ) pe L) (ObjectLift.labelObjIso (Φ := Φ) pe (List.ofFn R)))
      (labelAppendSplit M₁ (List.ofFn R) L) (labelAppendSplit M₀ (List.ofFn R) L) := by
  apply comm_labels
  intro i A hi
  by_cases h : i < n
  · let j : Fin n := ⟨i, h⟩
    have hj : At (List.ofFn R) i (R j) := by simp [At, j, h]
    have eq : A = R j := by
      apply Option.some.inj
      rw [← hi]
      have hlt : i < (List.ofFn R).length := by simpa using h
      rw [List.getElem?_append_left hlt]
      exact hj
    subst A
    rw [labelAppendSplit_local M₁ R L j hi hj, labelAppendSplit_local M₀ R L j hi hj]
    exact (comm_labelInject (Φ := Φ) pe hj).comp (comm_inr _ _)
  · let j := i - n
    have eq : n + j = i := by dsimp [j]; omega
    have hj : At L j A := by
      change (List.ofFn R ++ L)[i]? = some A at hi
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h), List.length_ofFn] at hi
      exact hi
    have transport (k : Nat) (e : n + j = k) (hk : At (List.ofFn R ++ L) k A) :
        Comm (Iso.refl ((M₀).obj A))
          (sumIso (ObjectLift.labelObjIso (Φ := Φ) pe L) (ObjectLift.labelObjIso (Φ := Φ) pe (List.ofFn R)))
          (labelInject M₁ k hk ≫ labelAppendSplit M₁ (List.ofFn R) L)
          (labelInject M₀ k hk ≫ labelAppendSplit M₀ (List.ofFn R) L) := by
      subst k
      rw [labelAppendSplit_exit M₁ R L hj hk, labelAppendSplit_exit M₀ R L hj hk]
      exact (comm_labelInject (Φ := Φ) pe hj).comp (comm_inl _ _)
    exact transport i eq hi


private theorem comm_labelObjToFinite {n : Nat} (R : Fin n → τ) :
    Comm (ObjectLift.labelObjIso (Φ := Φ) pe (List.ofFn R)) (finiteIso pe R)
      (labelObjToFinite M₁ R) (labelObjToFinite M₀ R) := by
  apply comm_labels
  intro i A hi
  obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp hi
  let j : Fin n := ⟨i, by simpa using hlt⟩
  have eq : R j = A := by simpa [j] using e
  clear e
  subst A
  rw [labelObjToFinite_local M₁ R j hi, labelObjToFinite_local M₀ R j hi]
  exact comm_finiteLabelInject pe R j

set_option hygiene false in
local notation "labels" => ObjectLift.labelObjIso (Φ := Φ) pe

private theorem comm_region_iff {Γ : VCtx τ} {L : LCtx τ}
    {f : (inc₁).obj (ctxObj M₁ Γ) ⟶ (inc₁).obj (labelObj M₁ L)}
    {g : (inc₀).obj (ctxObj M₀ Γ) ⟶ (inc₀).obj (labelObj M₀ L)} :
    CompComm inc₀ (contextIso pe Γ) ((labels) L) f g ↔
      ObjectLift.regionHomEquiv (Φ := Φ) pe Γ L f = g :=
  Comm.iff_homCongr _ _ f g

private noncomputable def collectiveHomEquiv {n : Nat} (Γ : VCtx τ) (R : Fin n → τ) (L : LCtx τ) :
    ((inc₁).obj (ctxObj M₁ Γ ⊗ finiteLabelObj M₁ R) ⟶ (inc₁).obj (labelObj M₁ (List.ofFn R ++ L))) ≃
    ((inc₀).obj (ctxObj M₀ Γ ⊗ finiteLabelObj M₀ R) ⟶ (inc₀).obj (labelObj M₀ (List.ofFn R ++ L))) :=
  Iso.homCongr (C := C₀) ((inc₀).mapIso (prodIso (contextIso pe Γ) (finiteIso pe R)))
    ((inc₀).mapIso ((labels) (List.ofFn R ++ L)))

private theorem comm_collective {n : Nat} {Γ : VCtx τ} {R : Fin n → τ} {L : LCtx τ}
    {f₁ : ∀ i, (inc₁).obj (ctxObj M₁ (R i :: Γ)) ⟶ (inc₁).obj (labelObj M₁ (List.ofFn R ++ L))}
    {f₀ : ∀ i, (inc₀).obj (ctxObj M₀ (R i :: Γ)) ⟶ (inc₀).obj (labelObj M₀ (List.ofFn R ++ L))}
    {g₁ : (inc₁).obj (ctxObj M₁ Γ ⊗ finiteLabelObj M₁ R) ⟶ (inc₁).obj (labelObj M₁ (List.ofFn R ++ L))}
    {g₀ : (inc₀).obj (ctxObj M₀ Γ ⊗ finiteLabelObj M₀ R) ⟶ (inc₀).obj (labelObj M₀ (List.ofFn R ++ L))}
    (hf : ∀ i, CompComm inc₀ (contextIso pe (R i :: Γ)) ((labels) (List.ofFn R ++ L)) (f₁ i) (f₀ i))
    (hg : CompComm inc₀ (prodIso (contextIso pe Γ) (finiteIso pe R)) ((labels) (List.ofFn R ++ L)) g₁ g₀) :
    CollectiveDenotes inc₁ M₁ Γ R L f₁ g₁ ↔ CollectiveDenotes inc₀ M₀ Γ R L f₀ g₀ := by
  have compare (i : Fin n) := (comm_map inc₀ (comm_tensor (comm_id (contextIso pe Γ))
    (comm_finiteLabelInject pe R i))).comp hg
  constructor
  · intro h
    constructor
    intro i
    have e := compare i
    rw [← contextIso_cons, h.restrict i] at e
    exact (cancel_epi ((inc₀).mapIso (contextIso pe (R i :: Γ))).hom).mp (e.symm.trans (hf i))
  · intro h
    constructor
    intro i
    have e := compare i
    rw [← contextIso_cons, h.restrict i] at e
    exact (cancel_mono ((inc₀).mapIso ((labels) (List.ofFn R ++ L))).hom).mp (e.trans (hf i).symm)

private theorem comm_cfg {n : Nat} {Γ : VCtx τ} {R : Fin (n + 1) → τ} {L : LCtx τ}
    {e₁ : (inc₁).obj (ctxObj M₁ Γ) ⟶ (inc₁).obj (labelObj M₁ (List.ofFn R ++ L))}
    {e₀ : (inc₀).obj (ctxObj M₀ Γ) ⟶ (inc₀).obj (labelObj M₀ (List.ofFn R ++ L))}
    {g₁ : (inc₁).obj (ctxObj M₁ Γ ⊗ finiteLabelObj M₁ R) ⟶ (inc₁).obj (labelObj M₁ (List.ofFn R ++ L))}
    {g₀ : (inc₀).obj (ctxObj M₀ Γ ⊗ finiteLabelObj M₀ R) ⟶ (inc₀).obj (labelObj M₀ (List.ofFn R ++ L))}
    (he : CompComm inc₀ (contextIso pe Γ) ((labels) (List.ofFn R ++ L)) e₁ e₀)
    (hg : CompComm inc₀ (prodIso (contextIso pe Γ) (finiteIso pe R)) ((labels) (List.ofFn R ++ L)) g₁ g₀) :
    CompComm inc₀ (contextIso pe Γ) ((labels) L)
      (caseWithContext inc₁ (e₁ ≫ (inc₁).map (labelAppendSplit M₁ (List.ofFn R) L)) ((inc₁).map (snd _ _))
        (contextualLoop inc₁ ((inc₁).map ((𝟙 (ctxObj M₁ Γ)) ⊗ₘ labelObjToFinite M₁ R) ≫
          g₁ ≫ (inc₁).map (labelAppendSplit M₁ (List.ofFn R) L))))
      (caseWithContext inc₀ (e₀ ≫ (inc₀).map (labelAppendSplit M₀ (List.ofFn R) L)) ((inc₀).map (snd _ _))
        (contextualLoop inc₀ ((inc₀).map ((𝟙 (ctxObj M₀ Γ)) ⊗ₘ labelObjToFinite M₀ R) ≫
          g₀ ≫ (inc₀).map (labelAppendSplit M₀ (List.ofFn R) L)))) := by
  let split := comm_map inc₀ (comm_labelAppendSplit pe R L)
  let pack := comm_map inc₀ (comm_tensor (comm_id (contextIso pe Γ)) (comm_labelObjToFinite pe R))
  exact comm_case inc₀ (he.comp split) (comm_map inc₀ (comm_snd (contextIso pe Γ) ((labels) L)))
    (comm_contextualLoop inc₀ (pack.comp (hg.comp split)))

set_option hygiene false in
local notation "payload" A => (Iso.refl ((M₀).obj A))

private theorem comm_lookup {Γ : VCtx τ} {i : Nat} {A : τ} (h : At Γ i A) :
    Comm (contextIso (Φ := Φ) pe Γ) (payload A) (lookup M₁ i h) (lookup M₀ i h) := by
  induction Γ generalizing i with
  | nil => simp [At] at h
  | cons B Γ ih =>
      cases i with
      | zero =>
          have e : B = A := Option.some.inj h
          subst A
          rw [contextIso_cons]
          exact comm_snd (contextIso pe Γ) (payload B)
      | succ i =>
          rw [contextIso_cons]
          exact (comm_fst (contextIso pe Γ) (payload B)).comp (ih h)

private theorem comm_typeProduct (A B : τ) :
    Comm (payload (product A B)) (prodIso (X := (M₁).obj A) (Y := (M₁).obj B) (payload A) (payload B))
      ((M₁).productIso A B).hom ((M₀).productIso A B).hom := by
  rw [show prodIso (X := (M₁).obj A) (Y := (M₁).obj B) (payload A) (payload B) =
      Iso.refl ((M₀).obj A ⊗ (M₀).obj B) from prodIso_eqToIso rfl rfl]
  change ((M₀).productIso A B).hom ≫ 𝟙 _ = 𝟙 _ ≫ ((M₀).productIso A B).hom
  simp

private theorem comm_typeSum (A B : τ) :
    Comm (payload (coprod A B)) (sumIso (X := (M₁).obj A) (Y := (M₁).obj B) (payload A) (payload B))
      ((M₁).coprodIso A B).hom ((M₀).coprodIso A B).hom := by
  let e := CategoryTheory.FreydCategory.ObjectLift.coprodIso ((M₁).obj A) ((M₁).obj B)
  change (((M₀).coprodIso A B).hom ≫ e.hom) ≫
    (e.inv ≫ coprod.map (𝟙 ((M₀).obj A)) (𝟙 ((M₀).obj B))) = 𝟙 _ ≫ ((M₀).coprodIso A B).hom
  simp

private theorem comm_unit (Γ : VCtx τ) :
    Comm (contextIso (Φ := Φ) pe Γ) (payload (unit : τ))
      (CartesianMonoidalCategory.toUnit _ ≫ (M₁).unitIso.inv)
      (CartesianMonoidalCategory.toUnit _ ≫ (M₀).unitIso.inv) := by
  change (CartesianMonoidalCategory.toUnit (ctxObj M₁ Γ).down ≫ (M₀).unitIso.inv) ≫ 𝟙 _ =
    (contextIso pe Γ).hom ≫ CartesianMonoidalCategory.toUnit (ctxObj M₀ Γ) ≫ (M₀).unitIso.inv
  rw [← Category.assoc, CartesianMonoidalCategory.comp_toUnit, Category.comp_id]

private theorem comm_abort (A : τ) :
    Comm (payload (empty : τ)) (payload A) ((M₁).emptyIsInitial.to ((M₁).obj A))
      ((M₀).emptyIsInitial.to ((M₀).obj A)) :=
  (M₀).emptyIsInitial.hom_ext _ _

private theorem comm_opcode (op : Φ) :
    CompComm inc₀ (payload (instrSrc op)) (payload (instrTrg op))
      ((ObjectLift.instructions pe).denote op) ((Values.Presented.instructions P).denote op) := by
  change ((Values.Presented.instructions P).denote op) ≫ (inc₀).map (𝟙 _) =
    (inc₀).map (𝟙 _) ≫ ((Values.Presented.instructions P).denote op)
  simp

private theorem comm_unpack (Γ : VCtx τ) (A B : τ) :
    CompComm inc₀ (prodIso (contextIso pe Γ) (payload (product A B))) (contextIso pe (B :: A :: Γ))
      ((inc₁).map ((𝟙 _) ⊗ₘ ((M₁).productIso A B).hom) ≫ (inc₁).map (ctxPairIso M₁ Γ A B).hom)
      ((inc₀).map ((𝟙 _) ⊗ₘ ((M₀).productIso A B).hom) ≫ (inc₀).map (ctxPairIso M₀ Γ A B).hom) := by
  rw [contextIso_cons, contextIso_cons]
  exact (comm_map inc₀ (comm_tensor (comm_id (contextIso pe Γ)) (comm_typeProduct pe A B))).comp
    (comm_map inc₀ (comm_assoc_inv (contextIso pe Γ) (payload A) (payload B)))

private theorem comm_bind_term {Γ : VCtx τ} {A : τ}
    {Y : ObjectLift.Values₁ (τ := τ) (Φ := Φ) pe} {Y' : V₀} {y : Y.down ≅ Y'}
    {f : (inc₁).obj (ctxObj M₁ Γ) ⟶ (inc₁).obj ((M₁).obj A)}
    {g : (inc₀).obj (ctxObj M₀ Γ) ⟶ (inc₀).obj ((M₀).obj A)}
    {k : (inc₁).obj (ctxObj M₁ (A :: Γ)) ⟶ (inc₁).obj Y}
    {l : (inc₀).obj (ctxObj M₀ (A :: Γ)) ⟶ (inc₀).obj Y'}
    (hf : CompComm inc₀ (contextIso pe Γ) (payload A) f g)
    (hk : CompComm inc₀ (contextIso pe (A :: Γ)) y k l) :
    CompComm inc₀ (contextIso pe Γ) y (bind inc₁ f k) (bind inc₀ g l) :=
  comm_bind inc₀ hf ((contextIso_cons (Φ := Φ) pe Γ A) ▸ hk)

private theorem comm_case_term {Γ : VCtx τ} {A B : τ}
    {Y : ObjectLift.Values₁ (τ := τ) (Φ := Φ) pe} {Y' : V₀} {y : Y.down ≅ Y'}
    {f : (inc₁).obj (ctxObj M₁ Γ) ⟶ (inc₁).obj ((M₁).obj (coprod A B))}
    {g : (inc₀).obj (ctxObj M₀ Γ) ⟶ (inc₀).obj ((M₀).obj (coprod A B))}
    {l₁ : (inc₁).obj (ctxObj M₁ (A :: Γ)) ⟶ (inc₁).obj Y}
    {l₀ : (inc₀).obj (ctxObj M₀ (A :: Γ)) ⟶ (inc₀).obj Y'}
    {r₁ : (inc₁).obj (ctxObj M₁ (B :: Γ)) ⟶ (inc₁).obj Y}
    {r₀ : (inc₀).obj (ctxObj M₀ (B :: Γ)) ⟶ (inc₀).obj Y'}
    (he : CompComm inc₀ (contextIso pe Γ) (payload (coprod A B)) f g)
    (hl : CompComm inc₀ (contextIso pe (A :: Γ)) y l₁ l₀)
    (hr : CompComm inc₀ (contextIso pe (B :: Γ)) y r₁ r₀) :
    CompComm inc₀ (contextIso pe Γ) y
      (caseWithContext inc₁ (f ≫ (inc₁).map ((M₁).coprodIso A B).hom) l₁ r₁)
      (caseWithContext inc₀ (g ≫ (inc₀).map ((M₀).coprodIso A B).hom) l₀ r₀) :=
  comm_case inc₀ (he.comp (comm_map inc₀ (comm_typeSum pe A B)))
    ((contextIso_cons (Φ := Φ) pe Γ A) ▸ hl) ((contextIso_cons (Φ := Φ) pe Γ B) ▸ hr)

private theorem term_down {Γ : VCtx τ} {t : Tm Φ} {A : τ} {h : Tm.HasType Γ t A}
    {f : (inc₁).obj (ctxObj M₁ Γ) ⟶ (inc₁).obj ((M₁).obj A)}
    (d : Denotes inc₁ M₁ h f) :
    ∃ g, Denotes inc₀ M₀ h g ∧ CompComm inc₀ (contextIso pe Γ) (payload A) f g := by
  induction d with
  | var hi => exact ⟨_, .var hi, comm_map inc₀ (comm_lookup pe hi)⟩
  | unit => exact ⟨_, .unit, comm_map inc₀ (comm_unit pe _)⟩
  | op _ ih =>
      obtain ⟨_, d, e⟩ := ih
      exact ⟨_, .op d, e.comp (comm_opcode pe _)⟩
  | let₁ _ _ iha ihb =>
      obtain ⟨_, da, ea⟩ := iha
      obtain ⟨_, db, eb⟩ := ihb
      exact ⟨_, .let₁ da db, comm_bind_term pe ea eb⟩
  | pair _ _ iha ihb =>
      obtain ⟨_, da, ea⟩ := iha
      obtain ⟨_, db, eb⟩ := ihb
      exact ⟨_, .pair da db, (comm_pair inc₀ ea eb).comp (comm_map inc₀ (comm_typeProduct pe _ _).inv)⟩
  | let₂ _ _ iha ihb =>
      obtain ⟨_, da, ea⟩ := iha
      obtain ⟨_, db, eb⟩ := ihb
      have e := comm_bind inc₀ ea ((comm_unpack pe _ _ _).comp eb)
      exact ⟨_, .let₂ da db, by simpa only [Category.assoc] using e⟩
  | inl _ ih =>
      obtain ⟨_, d, e⟩ := ih
      exact ⟨_, .inl d, e.comp (comm_map inc₀ ((comm_inl (payload _) (payload _)).comp (comm_typeSum pe _ _).inv))⟩
  | inr _ ih =>
      obtain ⟨_, d, e⟩ := ih
      exact ⟨_, .inr d, e.comp (comm_map inc₀ ((comm_inr (payload _) (payload _)).comp (comm_typeSum pe _ _).inv))⟩
  | case _ _ _ ihe ihl ihr =>
      obtain ⟨_, de, ee⟩ := ihe
      obtain ⟨_, dl, el⟩ := ihl
      obtain ⟨_, dr, er⟩ := ihr
      exact ⟨_, .case de dl dr, comm_case_term pe ee el er⟩
  | abort _ ih =>
      obtain ⟨_, d, e⟩ := ih
      exact ⟨_, .abort d, e.comp (comm_map inc₀ (comm_abort pe _))⟩

private theorem term_up {Γ : VCtx τ} {t : Tm Φ} {A : τ} {h : Tm.HasType Γ t A}
    {g : (inc₀).obj (ctxObj M₀ Γ) ⟶ (inc₀).obj ((M₀).obj A)}
    (d : Denotes inc₀ M₀ h g) :
    ∃ f, Denotes inc₁ M₁ h f ∧ CompComm inc₀ (contextIso pe Γ) (payload A) f g := by
  induction d with
  | var hi => exact ⟨_, .var hi, comm_map inc₀ (comm_lookup pe hi)⟩
  | unit => exact ⟨_, .unit, comm_map inc₀ (comm_unit pe _)⟩
  | op _ ih =>
      obtain ⟨_, d, e⟩ := ih
      exact ⟨_, .op d, e.comp (comm_opcode pe _)⟩
  | let₁ _ _ iha ihb =>
      obtain ⟨_, da, ea⟩ := iha
      obtain ⟨_, db, eb⟩ := ihb
      exact ⟨_, .let₁ da db, comm_bind_term pe ea eb⟩
  | pair _ _ iha ihb =>
      obtain ⟨_, da, ea⟩ := iha
      obtain ⟨_, db, eb⟩ := ihb
      exact ⟨_, .pair da db, (comm_pair inc₀ ea eb).comp (comm_map inc₀ (comm_typeProduct pe _ _).inv)⟩
  | let₂ _ _ iha ihb =>
      obtain ⟨_, da, ea⟩ := iha
      obtain ⟨_, db, eb⟩ := ihb
      have e := comm_bind inc₀ ea ((comm_unpack pe _ _ _).comp eb)
      exact ⟨_, .let₂ da db, by simpa only [Category.assoc] using e⟩
  | inl _ ih =>
      obtain ⟨_, d, e⟩ := ih
      exact ⟨_, .inl d, e.comp (comm_map inc₀ ((comm_inl (payload _) (payload _)).comp (comm_typeSum pe _ _).inv))⟩
  | inr _ ih =>
      obtain ⟨_, d, e⟩ := ih
      exact ⟨_, .inr d, e.comp (comm_map inc₀ ((comm_inr (payload _) (payload _)).comp (comm_typeSum pe _ _).inv))⟩
  | case _ _ _ ihe ihl ihr =>
      obtain ⟨_, de, ee⟩ := ihe
      obtain ⟨_, dl, el⟩ := ihl
      obtain ⟨_, dr, er⟩ := ihr
      exact ⟨_, .case de dl dr, comm_case_term pe ee el er⟩
  | abort _ ih =>
      obtain ⟨_, d, e⟩ := ih
      exact ⟨_, .abort d, e.comp (comm_map inc₀ (comm_abort pe _))⟩

private theorem region_of_comm {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ}
    {h : Region.HasType Γ r L}
    {f : (inc₁).obj (ctxObj M₁ Γ) ⟶ (inc₁).obj (labelObj M₁ L)}
    {g : (inc₀).obj (ctxObj M₀ Γ) ⟶ (inc₀).obj (labelObj M₀ L)}
    (e : CompComm inc₀ (contextIso pe Γ) ((labels) L) f g) (d : RegionDenotes inc₀ M₀ h g) :
    RegionDenotes inc₀ M₀ h (ObjectLift.regionHomEquiv pe Γ L f) :=
  ((comm_region_iff pe).mp e).symm ▸ d

/-- The comparison transports every lifted region derivation, including nested CFGs. -/
theorem region_down {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} {h : Region.HasType Γ r L}
    {f : (inc₁).obj (ctxObj M₁ Γ) ⟶ (inc₁).obj (labelObj M₁ L)}
    (d : RegionDenotes inc₁ M₁ h f) :
    RegionDenotes inc₀ M₀ h (ObjectLift.regionHomEquiv pe Γ L f) := by
  induction d with
  | br d =>
      obtain ⟨_, d', e⟩ := term_down pe d
      exact region_of_comm pe (e.comp (comm_map inc₀ (comm_labelInject pe _))) (.br d')
  | let₁ da _ ih =>
      obtain ⟨_, d, e⟩ := term_down pe da
      exact region_of_comm pe (comm_bind_term pe e ((comm_region_iff pe).mpr rfl)) (.let₁ d ih)
  | @let₂ Γ₀ _ A B _ _ _ L₀ _ fb da _ ih =>
      obtain ⟨_, d, e⟩ := term_down pe da
      refine region_of_comm pe ?_ (.let₂ d ih)
      have ec := (comm_region_iff pe (Γ := B :: A :: Γ₀) (L := L₀) (f := fb)).mpr rfl
      have eq := comm_bind inc₀ e ((comm_unpack pe Γ₀ A B).comp ec)
      simpa only [Category.assoc] using eq
  | case de _ _ ihl ihr =>
      obtain ⟨_, d, e⟩ := term_down pe de
      exact region_of_comm pe (comm_case_term pe e ((comm_region_iff pe).mpr rfl)
        ((comm_region_iff pe).mpr rfl)) (.case d ihl ihr)
  | cfgZero he hb _ ih => exact .cfgZero he hb ih
  | @cfg _ R Γ₀ L₀ _ _ he hb fe fb collective _ _ dc ihe ihb =>
      let g := collectiveHomEquiv (Φ := Φ) pe Γ₀ R L₀ collective
      have hg : CompComm inc₀ (prodIso (contextIso pe Γ₀) (finiteIso pe R))
          ((labels) (List.ofFn R ++ L₀)) collective g := (Comm.iff_homCongr _ _ _ _).mpr rfl
      have hrows i := (comm_region_iff pe (Γ := R i :: Γ₀) (L := List.ofFn R ++ L₀) (f := fb i)).mpr rfl
      have packed := (comm_collective pe hrows hg).mp dc
      have entry := (comm_region_iff pe (Γ := Γ₀) (L := List.ofFn R ++ L₀) (f := fe)).mpr rfl
      exact region_of_comm pe (comm_cfg pe entry hg) (.cfg he hb ihe ihb packed)

private theorem comm_region_up {Γ : VCtx τ} {L : LCtx τ}
    (g : (inc₀).obj (ctxObj M₀ Γ) ⟶ (inc₀).obj (labelObj M₀ L)) :
    CompComm inc₀ (contextIso pe Γ) ((labels) L) ((ObjectLift.regionHomEquiv pe Γ L).symm g) g :=
  (comm_region_iff pe).mpr (Equiv.apply_symm_apply _ g)

private theorem region_of_comm_up {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ}
    {h : Region.HasType Γ r L}
    {f : (inc₁).obj (ctxObj M₁ Γ) ⟶ (inc₁).obj (labelObj M₁ L)}
    {g : (inc₀).obj (ctxObj M₀ Γ) ⟶ (inc₀).obj (labelObj M₀ L)}
    (e : CompComm inc₀ (contextIso pe Γ) ((labels) L) f g) (d : RegionDenotes inc₁ M₁ h f) :
    RegionDenotes inc₁ M₁ h ((ObjectLift.regionHomEquiv pe Γ L).symm g) := by
  rw [← (comm_region_iff pe).mp e, Equiv.symm_apply_apply]
  exact d

/-- The inverse comparison reconstructs a lifted derivation from an original derivation. -/
theorem region_up {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} {h : Region.HasType Γ r L}
    {g : (inc₀).obj (ctxObj M₀ Γ) ⟶ (inc₀).obj (labelObj M₀ L)}
    (d : RegionDenotes inc₀ M₀ h g) :
    RegionDenotes inc₁ M₁ h ((ObjectLift.regionHomEquiv pe Γ L).symm g) := by
  induction d with
  | br d =>
      obtain ⟨_, d', e⟩ := term_up pe d
      exact region_of_comm_up pe (e.comp (comm_map inc₀ (comm_labelInject pe _))) (.br d')
  | let₁ da _ ih =>
      obtain ⟨_, d, e⟩ := term_up pe da
      exact region_of_comm_up pe (comm_bind_term pe e (comm_region_up pe _)) (.let₁ d ih)
  | @let₂ Γ₀ _ A B _ _ _ L₀ _ fb da _ ih =>
      obtain ⟨_, d, e⟩ := term_up pe da
      refine region_of_comm_up pe ?_ (.let₂ d ih)
      have ec := comm_region_up pe (Γ := B :: A :: Γ₀) (L := L₀) fb
      have eq := comm_bind inc₀ e ((comm_unpack pe Γ₀ A B).comp ec)
      simpa only [Category.assoc] using eq
  | case de _ _ ihl ihr =>
      obtain ⟨_, d, e⟩ := term_up pe de
      exact region_of_comm_up pe (comm_case_term pe e (comm_region_up pe _) (comm_region_up pe _))
        (.case d ihl ihr)
  | cfgZero he hb _ ih => exact .cfgZero he hb ih
  | @cfg _ R Γ₀ L₀ _ _ he hb fe fb collective _ _ dc ihe ihb =>
      let g := (collectiveHomEquiv (Φ := Φ) pe Γ₀ R L₀).symm collective
      have hg : CompComm inc₀ (prodIso (contextIso pe Γ₀) (finiteIso pe R))
          ((labels) (List.ofFn R ++ L₀)) g collective :=
        (Comm.iff_homCongr _ _ _ _).mpr (Equiv.apply_symm_apply (collectiveHomEquiv pe Γ₀ R L₀) _)
      have hrows i := comm_region_up pe (Γ := R i :: Γ₀) (L := List.ofFn R ++ L₀) (fb i)
      have packed := (comm_collective pe hrows hg).mpr dc
      exact region_of_comm_up pe (comm_cfg pe (comm_region_up pe (Γ := Γ₀) (L := List.ofFn R ++ L₀) fe) hg)
        (.cfg he hb ihe ihb packed)

theorem coherence_iff : RegionTypingCoherent (Φ := Φ) inc₁ M₁ ↔
    RegionTypingCoherent (Φ := Φ) inc₀ M₀ := by
  constructor
  · intro coherent
    constructor
    intro Γ r L h f g df dg
    exact (ObjectLift.regionHomEquiv (Φ := Φ) pe Γ L).symm.injective
      (coherent.denotes_eq (region_up pe df) (region_up pe dg))
  · intro coherent
    constructor
    intro Γ r L h f g df dg
    exact (ObjectLift.regionHomEquiv (Φ := Φ) pe Γ L).injective
      (coherent.denotes_eq (region_down pe df) (region_down pe dg))

theorem original_valid
    (coherent : RegionTypingCoherent (Φ := Φ) inc₀ M₀)
    {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) (h : Valid hr hs) :
    denoteRegion inc₀ M₀ hr = denoteRegion inc₀ M₀ hs := by
  let := coherent
  have eq := ObjectLift.denote_eq_of_valid pe ((coherence_iff pe).mpr coherent) hr hs h
  have dr := (region_down pe (denoteRegion_spec inc₁ M₁ hr)).eq_denote
  have ds := (region_down pe (denoteRegion_spec inc₁ M₁ hs)).eq_denote
  exact dr.symm.trans ((congrArg (ObjectLift.regionHomEquiv pe Γ L) eq).trans ds)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.ObjectLift.Derivations
