module

public import Silmaril.SSA.Isotope.LetParIter.Institution.Restrictions.Thms
public import Silmaril.SSA.IndexedProducts.Presentations
public import Silmaril.SSA.IndexedProducts.Thms

/-!
# Finite parallel binders for LetParIter

An extension motivated by **Neel Krishnaswami**'s *ssa-v2*,
`notes/lab-assertions-par.md`. The underlying syntax, equations and
institution here are Silmaril's native proof-relevant LetParIter.
See `NOTICES/KrishnaswamiSSA` and the IndexedParallel guide.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

/-- Unit, the unique field, or a binary product with the remaining fields. -/
abbrev result (X : Fin k → τ) := IndexedProducts.fold unit product X

/-- The ith branch sees only the ambient contexts. -/
abbrev Branches (P : InstrSig τ ε) (Γ : Ctx ν τ) (β : BoundCtx τ n) (X : Fin k → τ) :=
  (i : Fin k) → Expr P Γ β (X i)

/-- A single binary product of results, with parallel branch execution. -/
def gather : {k : Nat} → (X : Fin k → τ) → Branches P Γ β X → Expr P Γ β (result X)
  | 0, _, _ => ⟨_, .unit⟩
  | 1, _, e => e 0
  | _+2, X, e => (e 0).par (gather (Fin.tail X) (Fin.tail e))

/-- The corresponding left-to-right computation. -/
def serial : {k : Nat} → (X : Fin k → τ) → Branches P Γ β X → Expr P Γ β (result X)
  | 0, _, _ => ⟨_, .unit⟩
  | 1, _, e => e 0
  | _+2, X, e => (e 0).pair (serial (Fin.tail X) (Fin.tail e))

/-- Extend by one slot per branch in order. The last field is the newest slot. -/
def scope : {n k : Nat} → BoundCtx τ n → (Fin k → τ) → Σ m, BoundCtx τ m
  | _, 0, β, _ => ⟨_, β⟩
  | _, _+1, β, X => scope (.snoc β (X 0)) (Fin.tail X)

/-- Change bound slots, preserving the exact typing. -/
def rename {m : Nat} {δ : BoundCtx τ m} (r : BoundCtx.Renaming β δ)
    (e : Expr P Γ β A) : Expr P Γ δ A := ⟨_, LetParIter.Typing.rename r e.typing⟩

/-- Destructure a *bound value*. Skip the old packed slot under each pair of new binders. -/
def unpack : {n k : Nat} → (β : BoundCtx τ n) → (X : Fin k → τ) →
    Expr P Γ (scope β X).2 B → Expr P Γ (.snoc β (result X)) B
  | _, 0, β, _, b => rename (.succ β unit) b
  | _, 1, _, _, b => b
  | _, _+2, β, X, b =>
    Expr.let₂ ⟨_, LetParIter.Typing.newest⟩
      (rename (.underTwoBinders β (result X) (X 0) (result (Fin.tail X)))
        (unpack (.snoc β (X 0)) (Fin.tail X) b))

/-- Run all branches and then the body. At arity two this is the native binary binder. -/
def letPar : {k : Nat} → (X : Fin k → τ) → Branches P Γ β X →
    Expr P Γ (scope β X).2 B → Expr P Γ β B
  | 0, _, _, b => b
  | 1, _, e, b => (e 0).let₁ b
  | _+2, X, e, b => Expr.let₂ (gather X e) (unpack (.snoc β (X 0)) (Fin.tail X) b)

/-- Native derivational equality. No equality of raw terms is required. -/
abbrev Related [Subtyping τ] (z : ε) (a b : Expr P Γ β A) :=
  LetParIter.Equiv z Γ a.typing b.typing

end Silmaril.SSA.IndexedParallel
