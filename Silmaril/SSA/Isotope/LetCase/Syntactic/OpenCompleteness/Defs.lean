module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Completeness.Defs

/-! # Validity of open refinements in all lawful models

`OpenModelValid pe R Γ β a b A` says that `a ≤ b` over the free context `Γ`
holds in every lawful ordered distributive Freyd model satisfying the closed
theory `R`. The model class is that of the closed `ModelValid`:
- `Type`-valued categories `V` and `C` with `Type`-valued homs (the universes
  of the native model);
- a `DistributiveFreydCategory J` with a central unit;
- a hom preorder satisfying `FreydLaws`;
- shared tensor comparisons (`tensorIso R S = eqToIso e`);
- pure primitives interpreted by value maps;
- every typed closed instance of `R` satisfied.

Typing coherence is required at both name universes: `Empty`, where `R`
lives, and `ν`, where the open terms live.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote TypingCoherent)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- `a ≤ b` over `Γ` holds in every lawful ordered distributive Freyd model
satisfying the closed theory `R`. -/
def OpenModelValid (pe : ε) (R : TypedRelation Empty Φ τ) {ν : Type} [DecidableEq ν]
    (Γ : Ctx ν τ) {n : Nat} (β : BoundCtx τ n) (a b : Tm ν Φ n) (A : τ) : Prop :=
  ∀ (V C : Type) [Category.{0} V] [Category.{0} C]
    [CartesianMonoidalCategory V] [SymmetricCategory V]
    [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
    [HasFiniteCoproducts V] [HasFiniteCoproducts C]
    [DistributiveTensor V] [DistributivePremonoidalCategory C]
    [∀ X Y : C, Preorder (X ⟶ Y)]
    (J : V ⥤ C) [DistributiveFreydCategory J] [FreydCategory.CentralUnit J]
    (M : TypeModel τ V) [InstructionModel J M Φ],
    Silmaril.Isotope.LetCase.Semantics.Categorical.Ordered.FreydLaws C →
    TypingCoherent J M Empty Φ → TypingCoherent J M ν Φ →
    (∀ X Y : V, ∃ e : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso e) →
    (∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p) →
    (∀ {k : Nat} {γ : BoundCtx τ k} {x y : Tm Empty Φ k} {B : τ}, R γ x y B →
      ∀ (dx : Derivation Φ Γ₀ γ x B) (dy : Derivation Φ Γ₀ γ y B), denote J M dx ≤ denote J M dy) →
    ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da ≤ denote J M db

end Silmaril.Isotope.LetCase.Syntactic
