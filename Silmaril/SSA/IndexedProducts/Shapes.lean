module

public import Silmaril.SSA.IndexedProducts.Thms
public import Silmaril.SSA.Isotope.Types.Thms

/-!
# Presentations of simple types

The normal forms are the existing `Silmaril.Ty` of λ_SSA. Constructor tags
distinguish indexed and ordinary pairs even at arity two.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts

universe u v w

inductive Profile where
  | binary
  | unaryBinary
  | indexed
  | mixed
  deriving DecidableEq

/-- Spelling of a product or sum. The unary constructor is a one-field wrapper. -/
inductive Spelling : Profile → Nat → Type where
  | nullary {p} : p ≠ .indexed → Spelling p 0
  | unary : Spelling .unaryBinary 1
  | binary {p} : p ≠ .indexed → Spelling p 2
  | indexed {p n} : p = .indexed ∨ p = .mixed → Spelling p n

def Profile.nil (p : Profile) : Spelling p 0 :=
  if h : p = .indexed then .indexed (.inl h) else .nullary h

def Profile.pair (p : Profile) : Spelling p 2 :=
  if h : p = .indexed then .indexed (.inl h) else .binary h

/-- Finite type trees. Each child may again use any spelling allowed by the profile. -/
inductive Shape (p : Profile) (α : Type u) where
  | atom : α → Shape p α
  | prod {n} : Spelling p n → (Fin n → Shape p α) → Shape p α
  | sum {n} : Spelling p n → (Fin n → Shape p α) → Shape p α

namespace Shape

variable {p : Profile} {α : Type u} {β : Type v} {τ : Type w}

/-- Simultaneous substitution preserves the physical spelling of each node. -/
def subst (f : α → Shape p β) : Shape p α → Shape p β
  | .atom a => f a
  | .prod s a => .prod s (fun i => subst f (a i))
  | .sum s a => .sum s (fun i => subst f (a i))

/-- Interpret the chosen arities in any algebra of binary type constructors. -/
def eval (D : Ty.Algebra τ) (f : α → τ) : Shape p α → τ
  | .atom a => f a
  | .prod _ a => fold D.unit D.product (fun i => eval D f (a i))
  | .sum _ a => fold D.empty D.coprod (fun i => eval D f (a i))

def expand : Shape p α → Ty α := eval (Ty.Algebra.ofTypeFormers _) Ty.base

/-- Quote a binary tree, using indexed arities 0 and 2 in the indexed-only profile. -/
def quote (p : Profile) : Ty α → Shape p α
  | .base a => .atom a
  | .product a b => .prod p.pair (Fin.cons (quote p a) (fun _ => quote p b))
  | .unit => .prod p.nil Fin.elim0
  | .coprod a b => .sum p.pair (Fin.cons (quote p a) (fun _ => quote p b))
  | .empty => .sum p.nil Fin.elim0

end Shape
end Silmaril.SSA.IndexedProducts
