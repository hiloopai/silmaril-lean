module

public import Silmaril.SSA.IndexedParallel.Scope
public import Silmaril.SSA.IndexedProducts.Effects

/-! # Ordered products and tagged alternatives inside native parallel programs -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

/-- The empty type, a singleton payload, or the unpadded sum of alternatives. -/
abbrev choice (X : Fin k → τ) := IndexedProducts.fold empty coprod X

/-- Evaluate the scrutinee even for an empty tuple. The body sees the fields in order. -/
def letTuple : {k : Nat} → (X : Fin k → τ) → Expr P Γ β (result X) →
    Expr P Γ (scope β X).2 B → Expr P Γ β B
  | 0, X, e, b => e.let₁ (unpack β X b)
  | 1, _, e, b => e.let₁ b
  | _+2, X, e, b => e.let₂ (unpack (.snoc β (X 0)) (Fin.tail X) b)

/-- Follow the injection path for the chosen branch. At arity one there is no tag. -/
def tag : {k : Nat} → (X : Fin k → τ) → (i : Fin k) → Expr P Γ β (X i) → Expr P Γ β (choice X)
  | 0, _, i => i.elim0
  | 1, _, i => Fin.cases id (fun j => j.elim0) i
  | _+2, X, i => Fin.cases (Expr.inl (h := LetParIter.hasCase))
      (fun j a => Expr.inr (h := LetParIter.hasCase) (tag (Fin.tail X) j a)) i

abbrev Arms (P : InstrSig τ ε) (Γ : Ctx ν τ) (β : BoundCtx τ n) (X : Fin k → τ) (B : τ) :=
  (i : Fin k) → Expr P Γ (.snoc β (X i)) B

/-- Keep the chosen payload at variable zero while skipping the right-sum temporary. -/
def tailArms (X : Fin (k + 1) → τ) (b : Arms P Γ β X B) :
    Arms P Γ (.snoc β (choice (Fin.tail X))) (Fin.tail X) B :=
  fun j => rename (.underBinder β (choice (Fin.tail X)) (X j.succ)) (b j.succ)

/-- Evaluate the scrutinee once. Only the selected arm runs. -/
def dispatch : {n k : Nat} → {β : BoundCtx τ n} → (X : Fin k → τ) →
    Expr P Γ β (choice X) → Arms P Γ β X B → Expr P Γ β B
  | _, 0, _, _, e, _ => Expr.abort (h := LetParIter.hasCase) e
  | _, 1, _, _, e, b => e.let₁ (b 0)
  | _, 2, _, _, e, b => Expr.case (h := LetParIter.hasCase) e (b 0) (b 1)
  | _, _+3, _, X, e, b => Expr.case (h := LetParIter.hasCase) e (b 0)
      (dispatch (Fin.tail X) ⟨_, LetParIter.Typing.newest⟩ (tailArms X b))

open LetIter.ProofRelevant.Semantics
variable [Subtyping τ] [TypeModel.{u, v} τ]

abbrev Alternative (X : Fin k → τ) := IndexedProducts.Variant (fun i => TyDen (X i))

/-- Decode an alternative with its tag, even when multiple types coincide. -/
def variants : {k : Nat} → (X : Fin k → τ) → TyDen (choice X) ≃ Alternative X
  | 0, _ => TypeModel.emptyEquiv.trans (Equiv.equivOfIsEmpty _ _)
  | 1, X => (Equiv.uniqueSigma (fun i => TyDen (X i))).symm
  | _+2, X => (TypeModel.coprodEquiv (X 0) (choice (Fin.tail X))).trans
      (((Equiv.refl _).sumCongr (variants (Fin.tail X))).trans
        (IndexedProducts.splitVariant (fun i => TyDen (X i))).symm)

end Silmaril.SSA.IndexedParallel
