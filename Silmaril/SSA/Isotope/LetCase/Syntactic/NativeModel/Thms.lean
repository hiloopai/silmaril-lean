module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.ValueFreyd.Thms
public import Silmaril.SSA.Isotope.LetCase.Categorical.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Packing.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.NativeModel

/-! # The native type and instruction models

For the native distributive Freyd category `valueInclusion pe`
(`Value τ Φ pe ⥤ Obj τ Φ pe`), LetCase syntax only:

- `nativeTypeModel`: the type `A` denotes the native object `A`. The product
  and unit comparisons are identities, since the tensor objects are shared
  definitionally. The coproduct comparison is `valueCoprodIso`, between the
  native and the chosen coproduct. `empty` is initial by `valueIsInitial`.
- `nativeInstructionModel`: a primitive `f` denotes the class of its
  one-variable term `op f x`. When `f` is pure, this class has the pure
  representative `op f x`.
- Representative equations for the combinators and the atomic derivation
  cases:
  - `extend_mk` and `bind_mk`: `extend` and `bind` on classes are the
    classes of `let₁ a (pair x₁ x₀)` and `let₁ a (let₁ (pair x₁ x₀) g)`;
  - `pair_mk`: sequential pairing of classes is the class of `pair a b`, for
    arbitrary (possibly effectful) `a` and `b`, run left to right;
  - `denote_unit`, `denote_op`, `denote_inl`, `denote_inr`, `denote_abort`,
    `denote_let₁`, `denote_pair` and `denote_let₂`. For `let₂`,
    `map_envPairHom` identifies the environment repacking with the native
    associator, then the whiskered inverse associator;
  - `denote_bv`: a bound variable denotes the class of its projection path
    `boundVarTm`;
  - `denote_fv_pure`: a free variable denotes a pure class.

Not yet proved, and needed for `TypingCoherent` and the reflection bridge:
the `case` derivation case, which needs the inverse value distributor and the
inverse coproduct comparison of `J`, and the canonical packing theorem
`denote d = [pack t]` for every derivation, with its free-context packing.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless (HasType Pure Refinement Tm Derivation)
open Silmaril.Isotope.LetIter.Semantics.Categorical
  (TypeModel InstructionModel ctxObj boundObj boundLookup boundVar envSnocIso freeLookup)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (duplicate extend)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)
local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

/-! ## Models -/

/-- A type denotes its native object. -/
@[expose] def nativeObj (A : τ) : Value τ Φ pe := ⟨⟨A⟩⟩

/-- **The native type model.** -/
@[expose, instance_reducible] noncomputable def nativeTypeModel : TypeModel τ (Value τ Φ pe) where
  obj := nativeObj pe
  productIso _ _ := Iso.refl _
  unitIso := Iso.refl _
  coprodIso A B := valueCoprodIso pe (nativeObj pe A) (nativeObj pe B)
  emptyIsInitial := valueIsInitial pe

/-- The class of `op f x`. -/
@[expose] def opHom (f : Φ) : (⟨instrSrc f⟩ : Obj τ Φ pe) ⟶ ⟨instrTrg f⟩ :=
  Quotient.mk _ ⟨.op f (.bv 0), .op .bv⟩

/-- **The native instruction model**: a primitive denotes its one-variable term. -/
noncomputable instance nativeInstructionModel :
    InstructionModel (valueInclusion (τ := τ) (Φ := Φ) pe) (nativeTypeModel pe) Φ where
  denote f := opHom pe f

/-- A pure primitive denotes a pure class. -/
theorem opHom_pure {f : Φ} (hf : IsPure pe f) : pureHoms pe (opHom (τ := τ) pe f) :=
  ⟨⟨.op f (.bv 0), .op .bv⟩, .op hf .bv, rfl⟩

/-! ## Combinators on representatives -/

theorem lift_eq_liftValue {T X Y : Value τ Φ pe} (f : T ⟶ X) (g : T ⟶ Y) :
    CartesianMonoidalCategory.lift f g = liftValue pe f g := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.lift_fst]; exact (liftValue_fst pe f g).symm
  · rw [CartesianMonoidalCategory.lift_snd]; exact (liftValue_snd pe f g).symm

/-- Duplication is the class of `pair x x`. -/
theorem duplicate_hom (R : Value τ Φ pe) :
    (valueInclusion pe).map (duplicate R) =
      (Quotient.mk _ ⟨.pair (.bv 0) (.bv 0), .pair .bv .bv⟩ : R.obj ⟶ R.obj ⊗ R.obj) := by
  rw [duplicate, lift_eq_liftValue]
  rfl

theorem extend_eq {R A : Value τ Φ pe} (f : R.obj ⟶ A.obj) :
    extend (valueInclusion pe) f = (valueInclusion pe).map (duplicate R) ≫ R.obj ◁ f := by
  have h : 𝟙 (R.obj ⊗ R.obj) ≫ (𝟙 R.obj ▷ R.obj ≫ R.obj ◁ f) ≫ 𝟙 (R.obj ⊗ A.obj) =
      R.obj ◁ f := by
    rw [PremonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp, Category.comp_id]
  exact congrArg ((valueInclusion pe).map (duplicate R) ≫ ·) h

/-- **`extend` keeps the input**: it is the class of `let₁ a (pair x₁ x₀)`. -/
theorem extend_mk {R A : Value τ Φ pe} (a : Carrier Φ R.obj.ty A.obj.ty) :
    extend (valueInclusion pe) (Quotient.mk _ a : R.obj ⟶ A.obj) =
      Quotient.mk _ ⟨.let₁ a.1 (.pair (.bv 1) (.bv 0)), .let₁ a.2 (.pair (.bv (ι := 1)) .bv)⟩ := by
  rw [extend_eq, duplicate_hom]
  exact Quotient.sound (Refinement.equiv (NativeModelProofs.extend_term pe a.2))

/-- **`bind` on classes**: the class of `let₁ a (let₁ (pair x₁ x₀) g)`. -/
theorem bind_mk {R A B : Value τ Φ pe} (a : Carrier Φ R.obj.ty A.obj.ty)
    (g : Carrier Φ (product R.obj.ty A.obj.ty) B.obj.ty) :
    LetIter.ProofRelevant.Semantics.Categorical.bind (valueInclusion pe)
        (Quotient.mk _ a : R.obj ⟶ A.obj)
        (Quotient.mk _ g : (R ⊗ A).obj ⟶ B.obj) =
      Quotient.mk _ ⟨.let₁ a.1 (.let₁ (.pair (.bv 1) (.bv 0)) (Tm.underBinder (Tm.underBinder g.1))),
        .let₁ a.2 (.let₁ (.pair (.bv (ι := 1)) .bv)
          (HasType.underBinder (HasType.underBinder g.2)))⟩ := by
  change extend (valueInclusion pe) _ ≫ _ = _
  rw [extend_mk]
  exact Quotient.sound (Refinement.equiv (NativeModelProofs.bind_term pe a.2 g.2))

/-- **Sequential pairing on classes is the class of `pair a b`.** -/
theorem pair_mk {R A B : Value τ Φ pe} (a : Carrier Φ R.obj.ty A.obj.ty)
    (b : Carrier Φ R.obj.ty B.obj.ty) :
    LetIter.ProofRelevant.Semantics.Categorical.pair (valueInclusion pe)
        (Quotient.mk _ a : R.obj ⟶ A.obj) (Quotient.mk _ b : R.obj ⟶ B.obj) =
      Quotient.mk _ ⟨.pair a.1 b.1, .pair a.2 b.2⟩ := by
  change extend (valueInclusion pe) (Quotient.mk _ a : R.obj ⟶ A.obj) ≫
    (extend (valueInclusion pe) (Quotient.mk _ ⟨.let₁ fstTm (Tm.underBinder b.1),
        .let₁ fstTm_hasType (HasType.underBinder b.2)⟩ : (R ⊗ A).obj ⟶ B.obj) ≫
      (valueInclusion pe).map (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (R ⊗ A) B ≫ CartesianMonoidalCategory.snd R A)
        (CartesianMonoidalCategory.snd (R ⊗ A) B))) = _
  have h₂ := extend_mk pe (R := R ⊗ A) (A := B)
    ⟨.let₁ fstTm (Tm.underBinder b.1), .let₁ fstTm_hasType (HasType.underBinder b.2)⟩
  rw [extend_mk]
  erw [h₂]
  rw [lift_eq_liftValue]
  exact Quotient.sound (Refinement.equiv (NativeModelProofs.pair_term pe a.2 b.2))

/-! ## Atomic derivation cases -/

variable {ν : Type} [DecidableEq ν]

local notation "J" => valueInclusion (τ := τ) (Φ := Φ) pe
local notation "M" => nativeTypeModel (τ := τ) (Φ := Φ) pe

/-- Every value hom has a pure representative. -/
theorem map_pure {X Y : Value τ Φ pe} (g : X ⟶ Y) : pureHoms pe ((valueInclusion pe).map g) :=
  g.property

theorem toUnit_eq (X : Value τ Φ pe) :
    CartesianMonoidalCategory.toUnit X = toUnitValue pe X :=
  eq_toUnitValue pe _

theorem denote_unit {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} :
    denote J M (Derivation.unit (Φ := Φ) (Γ := Γ) (β := β)) = Quotient.mk _ ⟨.unit, .unit⟩ := by
  change (valueInclusion pe).map (CartesianMonoidalCategory.toUnit _ ≫ (Iso.refl _).inv) = _
  rw [Iso.refl_inv, Category.comp_id, toUnit_eq]
  rfl

theorem denote_op {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a : Tm ν Φ n} {f : Φ}
    (ha : Derivation Φ Γ β a (instrSrc f)) :
    denote J M (.op ha) = denote J M ha ≫ opHom pe f := rfl

theorem inl_valueCoprodIso_inv (X Y : Value τ Φ pe) :
    coprod.inl ≫ (valueCoprodIso pe X Y).inv = inlValue pe X Y := by
  rw [valueCoprodIso_inv_eq, coprod.inl_desc]

theorem inr_valueCoprodIso_inv (X Y : Value τ Φ pe) :
    coprod.inr ≫ (valueCoprodIso pe X Y).inv = inrValue pe X Y := by
  rw [valueCoprodIso_inv_eq, coprod.inr_desc]

theorem denote_inl {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a : Tm ν Φ n} {A B : τ}
    (ha : Derivation Φ Γ β a A) :
    denote J M (.inl (B := B) ha) = denote J M ha ≫ inlHom pe ⟨A⟩ ⟨B⟩ := by
  change denote J M ha ≫ (valueInclusion pe).map (coprod.inl ≫ (valueCoprodIso pe _ _).inv) = _
  rw [inl_valueCoprodIso_inv]
  rfl

theorem denote_inr {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {b : Tm ν Φ n} {A B : τ}
    (hb : Derivation Φ Γ β b B) :
    denote J M (.inr (A := A) hb) = denote J M hb ≫ inrHom pe ⟨A⟩ ⟨B⟩ := by
  change denote J M hb ≫ (valueInclusion pe).map (coprod.inr ≫ (valueCoprodIso pe _ _).inv) = _
  rw [inr_valueCoprodIso_inv]
  rfl

theorem denote_abort {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a : Tm ν Φ n} {C : τ}
    (ha : Derivation Φ Γ β a empty) :
    denote J M (.abort (C := C) ha) = denote J M ha ≫ abortHom pe ⟨C⟩ := by
  have h : (valueIsInitial pe).to ((nativeTypeModel (τ := τ) (Φ := Φ) pe).obj C) = abortValue pe _ := (valueIsInitial pe).hom_ext _ _
  change denote J M ha ≫ (valueInclusion pe).map ((valueIsInitial pe).to ((nativeTypeModel (τ := τ) (Φ := Φ) pe).obj C)) = _
  rw [h]
  rfl

theorem denote_let₁ {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a : Tm ν Φ n}
    {b : Tm ν Φ (n + 1)} {A B : τ} (ha : Derivation Φ Γ β a A) (hb : Derivation Φ Γ (.snoc β A) b B) :
    denote J M (.let₁ ha hb) =
      LetIter.ProofRelevant.Semantics.Categorical.bind J (denote J M ha)
        ((α_ (ctxObj M Γ).obj (boundObj M β).obj (⟨A⟩ : Obj τ Φ pe)).hom ≫ denote J M hb) := by
  change LetIter.ProofRelevant.Semantics.Categorical.bind J (denote J M ha)
    ((valueInclusion pe).map (envSnocIso M Γ β A).hom ≫ denote J M hb) = _
  rw [envSnocIso]
  change _ = LetIter.ProofRelevant.Semantics.Categorical.bind J (denote J M ha)
    ((α_ (ctxObj M Γ).obj (boundObj M β).obj ((nativeTypeModel (τ := τ) (Φ := Φ) pe).obj A).obj).hom ≫ denote J M hb)
  rw [associator_comparison]
  rfl

theorem denote_pair {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A B : τ}
    (ha : Derivation Φ Γ β a A) (hb : Derivation Φ Γ β b B) :
    denote J M (.pair ha hb) =
      LetIter.ProofRelevant.Semantics.Categorical.pair J (denote J M ha) (denote J M hb) := by
  change _ ≫ (valueInclusion pe).map (Iso.refl _).inv = _
  rw [Iso.refl_inv, CategoryTheory.Functor.map_id, Category.comp_id]

theorem associator_inv_comparison (X Y Z : Value τ Φ pe) :
    (α_ X.obj Y.obj Z.obj).inv = (valueInclusion pe).map (α_ X Y Z).inv := by
  refine Iso.inv_ext ?_
  rw [associator_comparison]
  exact congrArg InducedWideCategory.Hom.hom (α_ X Y Z).hom_inv_id

omit [DecidableEq ν] in
/-- The environment repacking of `let₂` is the native associator, then the
whiskered inverse associator. -/
theorem map_envPairHom {Γ : Ctx ν τ} {n : Nat} (β : BoundCtx τ n) (A B : τ) :
    (valueInclusion pe).map (LetIter.Semantics.Categorical.envPairHom M Γ β A B) =
      (α_ (ctxObj M Γ).obj (boundObj M β).obj (nativeObj pe A ⊗ nativeObj pe B).obj).hom ≫
        (ctxObj M Γ).obj ◁
          (α_ (boundObj M β).obj (nativeObj pe A).obj (nativeObj pe B).obj).inv := by
  rw [associator_comparison, associator_inv_comparison]
  exact congrArg (_ ≫ ·) (whiskerLeft_comparison pe _ _).symm

theorem denote_let₂ {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a : Tm ν Φ n}
    {c : Tm ν Φ (n + 2)} {A B C : τ} (ha : Derivation Φ Γ β a (product A B))
    (hc : Derivation Φ Γ ((β.snoc A).snoc B) c C) :
    denote J M (.let₂ ha hc) =
      LetIter.ProofRelevant.Semantics.Categorical.bind J (denote J M ha)
        ((valueInclusion pe).map (LetIter.Semantics.Categorical.envPairHom M Γ β A B) ≫
          denote J M hc) := by
  rw [denote]
  have h : (valueInclusion pe).map (𝟙 (LetIter.Semantics.Categorical.envObj
      (nativeTypeModel (τ := τ) (Φ := Φ) pe) Γ β) ⊗ₘ
        ((nativeTypeModel (τ := τ) (Φ := Φ) pe).productIso A B).hom) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_id]
    exact congrArg _ (MonoidalCategory.id_tensorHom_id _ _)
  rw [h]
  erw [Category.id_comp]
  rfl

theorem denote_fv_pure {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {x : ν} {A : τ}
    (h : Γ.lookup x = some A) :
    pureHoms pe (denote J M (Derivation.fv (Φ := Φ) (β := β) h)) :=
  (freeLookup M x h).property

/-! ## Bound variables -/

theorem boundLookupTm_hasType :
    {n : Nat} → (β : BoundCtx τ n) → (i : Fin n) →
      HasType Φ Γ₀ (.snoc .nil (boundObj M β).obj.ty) (boundLookupTm (Φ := Φ) i) (β.get i)
  | _ + 1, .snoc β A, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact sndTm_hasType
    · exact .let₁ fstTm_hasType (HasType.underBinder (boundLookupTm_hasType β j))

theorem boundLookup_hom :
    {n : Nat} → (β : BoundCtx τ n) → (i : Fin n) →
      (valueInclusion pe).map (boundLookup M (β := β) i) =
        Quotient.mk _ ⟨boundLookupTm (Φ := Φ) i, boundLookupTm_hasType pe β i⟩
  | _ + 1, .snoc β A, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (valueInclusion pe).map (fstValue pe _ _) ≫
        (valueInclusion pe).map (boundLookup M (β := β) j) = _
      rw [boundLookup_hom β j]
      rfl

/-- **A bound variable denotes its projection path.** -/
theorem denote_bv {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {i : Fin n} :
    denote J M (Derivation.bv (Φ := Φ) (Γ := Γ) (β := β) (ι := i)) =
      Quotient.mk _ ⟨boundVarTm (Φ := Φ) i,
        .let₁ sndTm_hasType (HasType.underBinder (boundLookupTm_hasType pe β i))⟩ := by
  change (valueInclusion pe).map (sndValue pe _ _) ≫
    (valueInclusion pe).map (boundLookup M (β := β) i) = _
  rw [boundLookup_hom pe β i]
  rfl

end Silmaril.Isotope.LetCase.Syntactic
