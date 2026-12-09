module

public import Silmaril.Logic.Smt.Defs
public import Init.Data.List.OfFn

/-!
# Finite guarded relation terms in the script SMT fragment

`baseTerms` masks each base edge at both endpoints. `warshallTerms` then
computes positive closure, without seeding the diagonal with identity.
Each stage inlines the previous stage's terms, so the expanded AST can grow
exponentially in the number of pivots. Stage sharing is not implemented here.
-/

@[expose] public section
namespace Silmaril.Logic.Smt.FiniteGuarded

abbrev TermMatrix (n : Nat) := Fin n → Fin n → Term
abbrev BoolMatrix (n : Nat) := Fin n → Fin n → Bool

def and (a b : Term) : Term := .app .and (.cons a (.cons b .nil))
def or (a b : Term) : Term := .app .or (.cons a (.cons b .nil))

def baseTerms {n : Nat} (active : Fin n → Term) (edge : TermMatrix n) : TermMatrix n :=
  fun a b => and (and (active a) (active b)) (edge a b)

def throughTerms {n : Nat} (r : TermMatrix n) (k : Fin n) : TermMatrix n :=
  fun a b => or (r a b) (and (r a k) (r k b))

def stages {n : Nat} : List (Fin n) → TermMatrix n → TermMatrix n
  | [], r => r
  | k :: ks, r => stages ks (throughTerms r k)

/-- The stage walker is head-first, so reversing the vertex list eliminates
from largest to smallest, matching the tail-first CAT evaluator. -/
def warshallTerms {n : Nat} : TermMatrix n → TermMatrix n :=
  stages (List.finRange n).reverse

def boolThrough {n : Nat} (r : BoolMatrix n) (k : Fin n) : BoolMatrix n :=
  fun a b => r a b || (r a k && r k b)

def boolStages {n : Nat} : List (Fin n) → BoolMatrix n → BoolMatrix n
  | [], r => r
  | k :: ks, r => boolStages ks (boolThrough r k)

def boolWarshall {n : Nat} (r : BoolMatrix n) : BoolMatrix n :=
  boolStages (List.finRange n).reverse r

/-- The Boolean interpretation of `baseTerms`. -/
def guardedBase {n : Nat} (active : Fin n → Bool) (edge : BoolMatrix n) : BoolMatrix n :=
  fun a b => active a && active b && edge a b

def relation {n : Nat} (active : Fin n → Bool) (edge : BoolMatrix n) : Fin n → Fin n → Prop :=
  fun a b => active a = true ∧ active b = true ∧ edge a b = true

end Silmaril.Logic.Smt.FiniteGuarded
