module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Defs
public import Silmaril.SSA.Isotope.LetCase.Categorical.Defs
public import Silmaril.SSA.Isotope.LetCase.Categorical.Ordered.Defs

/-! # The least typed pure-substitution closure of a closed primitive theory

`SubstClosure pe R` is the least theory that contains the well-typed instances
of `R` and is closed under pure typed bound substitution. Ill-typed instances
of `R` are left out: refinement only uses typed primitive instances, and every
model satisfies an ill-typed instance vacuously.

`ModelValid pe R β a b A` says that `a ≤ b` holds in every lawful ordered
distributive Freyd model that satisfies `R`. A model here consists of:

- a value category `V` and a computation category `C`, both in `Type` with
  `Type`-valued homs (the universes of the native model);
- a `DistributiveFreydCategory J` with a central unit;
- a type model `M` and an instruction model;
- a hom preorder satisfying `FreydLaws`.

It must also satisfy:

- `TypingCoherent J M Empty Φ`;
- shared tensor comparisons (`tensorIso R S = eqToIso e`);
- pure primitives interpreted by value maps;
- every instance of `R`.

These are exactly the hypotheses of direct refinement soundness.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- The least typed pure-substitution closure of `R`. -/
inductive SubstClosure (pe : ε) (R : TypedRelation Empty Φ τ) : TypedRelation Empty Φ τ where
  | base {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ} :
      R β a b A → HasType Φ Γ₀ β a A → HasType Φ Γ₀ β b A → SubstClosure pe R β a b A
  | subst {n m : Nat} {β : BoundCtx τ n} {β' : BoundCtx τ m} {a b : Tm Empty Φ n} {A : τ}
      {σ : Fin n → Tm Empty Φ m} :
      PureTypedSubst pe Γ₀ β β' σ → SubstClosure pe R β a b A →
        SubstClosure pe R β' (Tm.bsubst σ a) (Tm.bsubst σ b) A

/-- A nonempty example theory: a single primitive refinement `op f x ≤ x`, at
the one-variable context `x : instrSrc f`. -/
inductive OpRefinesId (f : Φ) : TypedRelation Empty Φ τ where
  | mk : OpRefinesId f (.snoc .nil (instrSrc f)) (.op f (.bv 0)) (.bv 0) (instrSrc f)

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote TypingCoherent)

/-- `a ≤ b` holds in every lawful ordered distributive Freyd model satisfying `R`. -/
def ModelValid (pe : ε) (R : TypedRelation Empty Φ τ) {n : Nat} (β : BoundCtx τ n)
    (a b : Tm Empty Φ n) (A : τ) : Prop :=
  ∀ (V C : Type) [Category.{0} V] [Category.{0} C]
    [CartesianMonoidalCategory V] [SymmetricCategory V]
    [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
    [HasFiniteCoproducts V] [HasFiniteCoproducts C]
    [DistributiveTensor V] [DistributivePremonoidalCategory C]
    [∀ X Y : C, Preorder (X ⟶ Y)]
    (J : V ⥤ C) [DistributiveFreydCategory J] [FreydCategory.CentralUnit J]
    (M : TypeModel τ V) [InstructionModel J M Φ],
    Silmaril.Isotope.LetCase.Semantics.Categorical.Ordered.FreydLaws C →
    TypingCoherent J M Empty Φ →
    (∀ X Y : V, ∃ e : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso e) →
    (∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p) →
    (∀ {k : Nat} {γ : BoundCtx τ k} {x y : Tm Empty Φ k} {B : τ}, R γ x y B →
      ∀ (dx : Derivation Φ Γ₀ γ x B) (dy : Derivation Φ Γ₀ γ y B), denote J M dx ≤ denote J M dy) →
    ∀ (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A), denote J M da ≤ denote J M db

end Silmaril.Isotope.LetCase.Syntactic
