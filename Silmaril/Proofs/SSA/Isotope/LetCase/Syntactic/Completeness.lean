module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Completeness.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.NativeReflection.Thms
public import Silmaril.SSA.Isotope.LetCase.Categorical.Equations.Thms

/-! # Proofs: completeness for closed LetCase syntax -/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.CompletenessProofs

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless
  (HasType Derivation Refinement Tm PureTypedSubst TypedRelation DerivSubst)
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel envObj)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote TypingCoherent)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-! ## The closure -/

theorem closure_hasType {R : TypedRelation Empty Φ τ} {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ} (h : SubstClosure pe R β a b A) :
    HasType Φ Γ₀ β a A ∧ HasType Φ Γ₀ β b A := by
  induction h with
  | base _ ha hb => exact ⟨ha, hb⟩
  | subst s _ ih => exact ⟨HasType.bsubst s.typed ih.1, HasType.bsubst s.typed ih.2⟩

theorem closure_substClosed (R : TypedRelation Empty Φ τ) : SubstClosed pe (SubstClosure pe R) :=
  fun s h => .subst s h

theorem closure_minimal {R R' : TypedRelation Empty Φ τ} (hR' : SubstClosed pe R')
    (hle : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}, R β a b A →
      HasType Φ Γ₀ β a A → HasType Φ Γ₀ β b A → R' β a b A)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ} (h : SubstClosure pe R β a b A) :
    R' β a b A := by
  induction h with
  | base hr ha hb => exact hle hr ha hb
  | subst s _ ih => exact hR' s ih

/-! ## Semantic satisfaction of the closure -/

section Semantic

variable {V C : Type*} [Category V] [Category C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [∀ X Y : C, Preorder (X ⟶ Y)]
  (J : V ⥤ C) [DistributiveFreydCategory J] (M : TypeModel τ V) [InstructionModel J M Φ]

/-- **A model satisfying `R` satisfies its substitution closure**, by the direct
substitution denotation lemma and monotone precomposition. -/
theorem closure_valid (L : Silmaril.Isotope.LetCase.Semantics.Categorical.Ordered.FreydLaws C)
    (coh : TypingCoherent J M Empty Φ)
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {R : TypedRelation Empty Φ τ}
    (hR : ∀ {k : Nat} {γ : BoundCtx τ k} {x y : Tm Empty Φ k} {B : τ}, R γ x y B →
      ∀ (dx : Derivation Φ Γ₀ γ x B) (dy : Derivation Φ Γ₀ γ y B), denote J M dx ≤ denote J M dy)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ} (h : SubstClosure pe R β a b A) :
    ∀ (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A), denote J M da ≤ denote J M db := by
  induction h with
  | base hr _ _ => exact hR hr
  | subst s h ih =>
    intro dx dy
    obtain ⟨ha, hb⟩ := closure_hasType pe h
    obtain ⟨da⟩ := Derivation.ofHasType ha
    obtain ⟨db⟩ := Derivation.ofHasType hb
    let ds : DerivSubst (Γ := Γ₀) _ _ _ := fun i => Classical.choice (Derivation.ofHasType (s.typed i))
    obtain ⟨p, hp, hda⟩ :=
      Silmaril.Isotope.LetCase.Semantics.Categorical.denote_pure_bsubst J M pureInstr da ds s.pure
    have hdb := Silmaril.Isotope.LetCase.Semantics.Categorical.denote_bsubst J M db ds p hp
    rw [coh dx (da.bsubst ds), coh dy (db.bsubst ds), hda, hdb]
    exact L.comp_mono le_rfl (ih da db)

end Semantic

/-! ## The native model as a lawful model -/

/-- The native tensor comparisons are shared. -/
theorem native_shared (X Y : Value τ Φ pe) :
    ∃ e : (valueInclusion pe).obj X ⊗ (valueInclusion pe).obj Y = (valueInclusion pe).obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := valueInclusion pe) X Y = eqToIso e :=
  ⟨rfl, (eqToIso_refl _).symm⟩

/-- Native pure primitives are value maps. -/
theorem native_pureInstr (f : Φ) (hf : IsPure pe f) :
    ∃ p : (nativeTypeModel (τ := τ) (Φ := Φ) pe).obj (instrSrc f) ⟶
        (nativeTypeModel (τ := τ) (Φ := Φ) pe).obj (instrTrg f),
      InstructionModel.denote (J := valueInclusion pe) (M := nativeTypeModel pe) f =
        (valueInclusion pe).map p :=
  ⟨⟨opHom (τ := τ) pe f, opHom_pure pe hf⟩, rfl⟩

/-- **Completeness and soundness against all lawful models**, for a
substitution-closed theory. -/
theorem refinement_iff_modelValid {R : TypedRelation Empty Φ τ} (hR : SubstClosed pe R)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (ha : HasType Φ Γ₀ β a A) (hb : HasType Φ Γ₀ β b A) :
    Refinement pe Γ₀ (theory R) β a b A ↔ ModelValid pe R β a b A := by
  constructor
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ L coh shared pureInstr hRm da db
    exact Silmaril.Isotope.LetCase.Semantics.Categorical.denote_le_of_refinement J M L coh shared
      pureInstr hRm h da db
  · intro hv
    obtain ⟨da⟩ := Derivation.ofHasType ha
    obtain ⟨db⟩ := Derivation.ofHasType hb
    let _ : ∀ X Y : Obj τ Φ pe, Preorder (X ⟶ Y) := fun X Y => order pe R X Y
    have := hv (Value τ Φ pe) (Obj τ Φ pe) (valueInclusion pe) (nativeTypeModel pe)
      (freydLaws pe hR) (typingCoherent pe Empty) (native_shared pe) (native_pureInstr pe)
      (fun h dx dy => native_validates pe hR h dx dy) da db
    exact (native_refinement_iff pe hR da db).1 this

/-- **Completeness and soundness against all lawful models for an arbitrary
closed theory**, through its least typed substitution closure. -/
theorem closure_refinement_iff_modelValid {R : TypedRelation Empty Φ τ}
    {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (ha : HasType Φ Γ₀ β a A) (hb : HasType Φ Γ₀ β b A) :
    Refinement pe Γ₀ (theory (SubstClosure pe R)) β a b A ↔ ModelValid pe R β a b A := by
  constructor
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ L coh shared pureInstr hRm da db
    exact Silmaril.Isotope.LetCase.Semantics.Categorical.denote_le_of_refinement J M L coh shared
      pureInstr (fun hc => closure_valid pe J M L coh pureInstr hRm hc) h da db
  · intro hv
    refine (refinement_iff_modelValid pe (closure_substClosed pe R) ha hb).2 ?_
    intro V C _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ L coh shared pureInstr hRc da db
    exact hv V C J M L coh shared pureInstr
      (fun hr dx dy => hRc (.base hr dx.toHasType dy.toHasType) dx dy) da db

end Silmaril.Isotope.LetCase.Syntactic.CompletenessProofs
