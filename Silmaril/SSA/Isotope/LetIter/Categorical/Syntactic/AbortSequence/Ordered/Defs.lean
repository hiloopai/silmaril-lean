module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.Validity.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Defs

/-! # The refinement order on the repaired syntactic computation homs

The repaired syntactic model behind `abortEquiv_iff_repairedLocallySmallValidity`
has computation category `RepairedSynCat pe`. It is the quotient of the exact
syntactic category by `repairedHomRel`, so a hom is determined by its
`repairedHomClass`: a class of one-variable thesis terms modulo native abort
equivalence (`repairedSetoid`).

For a primitive refinement theory `R` on native terms:

- `repairedTheory R` adds the abort-sequencing steps `AbortSequence`.
- `RepairedLe pe R` relates two thesis representatives when their native
  translations are related by `Refinement` over `repairedTheory R`.
- `classLe pe R` lifts `RepairedLe` to the repaired classes. It is well
  defined because abort equivalence is refinement over `AbortSequence`
  alone, hence contained in `RepairedLe` (`RepairedEqv.toLe`).
- `homClass pe` is the repaired class of a quotient hom. `repairedOrder pe R`
  orders quotient homs by `classLe` of their classes.

This is a preorder on the actual quotient homs, not on new syntax.

`RepairedOrderedValidity pe R da db` is the ordered analogue of the existing
`RepairedCategoricalValidity`. It ranges over the same model class (objects
and homs in the signature universe, central unit, typing coherence, shared
tensor comparisons, pure primitive interpretations). Each model additionally
carries a chosen hom preorder with `Ordered.Laws` in which the primitive
refinements `R` hold.
-/

@[expose] public section

universe u

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic

open CategoryTheory
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.LocallyNameless (AbortEquiv AbortSequence Refinement TypedRelation
  PureTypedSubst Tm)
open Silmaril.Thesis.LambdaIter.Syn (SynCat)

variable {τ Φ ε : Type u} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]

local notation "ThesisTm" => Thesis.LambdaIter.LocallyNameless.Tm
local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

local instance orderedThesisTypeFormers : Thesis.LambdaIter.TypeFormers τ :=
  Bridge.thesisTypeFormers τ
local instance orderedThesisHasTy : Thesis.LambdaIter.HasTy Φ τ :=
  Bridge.thesisHasTy Φ τ
local instance orderedThesisHasEff : Thesis.LambdaIter.HasEff Φ ε :=
  Bridge.thesisHasEff Φ ε

/-- The primitive theory extended by the abort-sequencing steps. -/
def repairedTheory (R : TypedRelation Empty Φ τ) : TypedRelation Empty Φ τ :=
  fun β a b A => R β a b A ∨ AbortSequence Γ₀ β a b A

/-- A primitive theory closed under pure typed substitution. -/
def SubstClosed (pe : ε) (R : TypedRelation Empty Φ τ) : Prop :=
  ∀ {n m : Nat} {β : BoundCtx τ n} {β' : BoundCtx τ m} {a b : Tm Empty Φ n} {A : τ}
    {σ : Fin n → Tm Empty Φ m},
    PureTypedSubst pe Γ₀ β β' σ → R β a b A → R β' (Tm.bsubst σ a) (Tm.bsubst σ b) A

variable (pe : ε) (R : TypedRelation Empty Φ τ)

/-- Repaired refinement between thesis representatives. -/
abbrev RepairedLe {n : Nat} (β : BoundCtx τ n) (a b : ThesisTm Empty Φ n) (A : τ) : Prop :=
  Refinement pe Γ₀ (repairedTheory R) β (Bridge.ofThesis a) (Bridge.ofThesis b) A

variable {pe} {R} in
/-- Abort equivalence is contained in repaired refinement. -/
theorem RepairedEqv.toLe {n : Nat} {β : BoundCtx τ n} {a b : ThesisTm Empty Φ n} {A : τ}
    (h : RepairedEqv pe β a b A) : RepairedLe pe R β a b A :=
  Refinement.monotone (fun s => Or.inr s) h

/-- Repaired refinement on repaired classes. -/
def classLe {n : Nat} {β : BoundCtx τ n} {A : τ} :
    Quotient (repairedSetoid (Φ := Φ) pe β A) → Quotient (repairedSetoid (Φ := Φ) pe β A) → Prop :=
  Quotient.lift₂ (fun a b => RepairedLe pe R β a.1 b.1 A) fun _ _ _ _ ha hb => propext
    ⟨fun h => (RepairedEqv.toLe (AbortEquiv.symm ha)).trans (h.trans (RepairedEqv.toLe hb)),
      fun h => (RepairedEqv.toLe ha).trans (h.trans (RepairedEqv.toLe (AbortEquiv.symm hb)))⟩

/-- The repaired class of a quotient computation hom. -/
def homClass {X Y : RepairedSynCat (τ := τ) (Φ := Φ) pe} (f : X ⟶ Y) :
    Quotient (repairedHomSetoid pe X.as Y.as) :=
  Quot.lift (repairedHomClass pe) (fun _ _ h => (HomRel.compClosure_iff_self _ _ _).1 h) f

/-- The refinement preorder on the repaired computation homs. -/
@[instance_reducible] def repairedOrder (X Y : RepairedSynCat (τ := τ) (Φ := Φ) pe) : Preorder (X ⟶ Y) where
  le f g := classLe pe R (homClass pe f) (homClass pe g)
  le_refl f := Quotient.inductionOn (homClass pe f) fun a =>
    a.2.elim fun h => RepairedEqv.toLe (RepairedEqv.of_eqv pe (.refl h))
  le_trans f g k := Quotient.inductionOn₃ (homClass pe f) (homClass pe g) (homClass pe k)
    fun _ _ _ h k => Refinement.trans h k

open Silmaril.Isotope.LetIter.LocallyNameless (Derivation) in
/-- Ordered validity in the coherent model class at the signature universe. -/
def RepairedOrderedValidity {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (da : Derivation Φ (Ctx.nil : Ctx Empty τ) β a A)
    (db : Derivation Φ (Ctx.nil : Ctx Empty τ) β b A) : Prop :=
  ∀ {V C : Type u} [Category.{u} V] [Category.{u} C]
    [CartesianMonoidalCategory V] [SymmetricCategory V]
    [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
    [Limits.HasFiniteCoproducts V] [Limits.HasFiniteCoproducts C]
    [DistributiveTensor V] [DistributivePremonoidalCategory C]
    [Iteration C] [ElgotCategory C] (J : V ⥤ C)
    [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    (model : TypeModel τ V) [InstructionModel J model Φ] (ord : ∀ X Y : C, Preorder (X ⟶ Y)),
    (letI := ord; Ordered.Laws C) →
    TypingCoherent (ν := Empty) J model Φ →
    (∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e) →
    (∀ f : Φ, IsPure pe f → ∃ p : model.obj (instrSrc f) ⟶ model.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := model) f = J.map p) →
    (letI := ord
     ∀ {m : Nat} {γ : BoundCtx τ m} {x y : Tm Empty Φ m} {B : τ}, R γ x y B →
      ∀ (dx : Derivation Φ (Ctx.nil : Ctx Empty τ) γ x B) (dy : Derivation Φ (Ctx.nil : Ctx Empty τ) γ y B),
        denote J model dx ≤ denote J model dy) →
    letI := ord
    denote J model da ≤ denote J model db

end Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic
