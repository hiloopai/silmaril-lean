module

public import Silmaril.SSA.IndexedLambdaSSA.Expansion.Thms
public import Silmaril.SSA.Isotope.Institution.Observational.Thms

/-! # Operational interpretation and ordered evaluation of fields -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope

universe u v w x

variable {p : Profile} {Φ : Type u} {α : Type v} {σ : Type w} {ν : Type x} {k n : Nat}

/-- Runtime representation, in the same order as the type fold. -/
abbrev pack (xs : Fin k → Value α) : Value α := IndexedProducts.fold .unit .pair xs

def variant (i : Fin k) (x : Value α) : Value α := tag .inl .inr i x

/-- Successive states are shared between adjacent computations. -/
def Sequence : {k : Nat} → (Fin k → σ → Value α → σ → Prop) →
    σ → (Fin k → Value α) → σ → Prop
  | 0, _, s, _, t => s = t
  | _ + 1, f, s, xs, t => ∃ m, f 0 s (xs 0) m ∧ Sequence (fun i => f i.succ) m (fun i => xs i.succ) t

/-- A projection needs only the pair constructors on its path. -/
def Selects : {k : Nat} → Fin k → Value α → Value α → Prop
  | 1, _, v, x => v = x
  | _ + 2, i, v, x =>
    Fin.cases (∃ y, v = .pair x y) (fun j => ∃ l r, v = .pair l r ∧ Selects j r x) i

variable (instr : Φ → Value α → σ → Value α → σ → Prop)

abbrev Expr.Eval (env : LambdaSSA.Semantics.Env α) (a : Expr p Φ) :=
  LambdaSSA.Semantics.Tm.Eval instr env a.expand

abbrev Region.Eval (env : LambdaSSA.Semantics.Env α) (r : Region p Φ) :=
  LambdaSSA.Semantics.Region.Eval instr env r.expand

abbrev Iter.Eval (free : ν → Value α) (bound : Fin n → Value α) (a : Iter p ν Φ n) :=
  LetIter.Semantics.Eval instr free bound a.expand

end Silmaril.SSA.IndexedLambdaSSA
