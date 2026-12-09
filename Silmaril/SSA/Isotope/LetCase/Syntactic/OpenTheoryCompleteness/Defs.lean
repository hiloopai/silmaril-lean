module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenCompleteness.Defs

/-! # Validity in all lawful models of an open primitive theory

`OpenTheoryModelValid pe Γ R' β a b A` says that `a ≤ b` over `Γ` holds in
every lawful ordered distributive Freyd model satisfying the **open** theory
`R'` itself: every typed instance of `R'` over `Γ`, in any bound context. The
model class is otherwise that of `OpenModelValid`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote TypingCoherent)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]

/-- `a ≤ b` over `Γ` holds in every lawful ordered distributive Freyd model
satisfying the open theory `R'`. -/
def OpenTheoryModelValid (pe : ε) {ν : Type} [DecidableEq ν] (Γ : Ctx ν τ)
    (R' : TypedRelation ν Φ τ) {n : Nat} (β : BoundCtx τ n) (a b : Tm ν Φ n) (A : τ) : Prop :=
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
    (∀ {k : Nat} {γ : BoundCtx τ k} {x y : Tm ν Φ k} {B : τ}, R' γ x y B →
      ∀ (dx : Derivation Φ Γ γ x B) (dy : Derivation Φ Γ γ y B), denote J M dx ≤ denote J M dy) →
    ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da ≤ denote J M db

end Silmaril.Isotope.LetCase.Syntactic
