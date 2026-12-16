module

public import Silmaril.SSA.SSANesting.Thms

/-!
# Higher-order label scope

Scoping syntax after Roland Leißa and Johannes Griebler, *SSA without
Dominance for Higher-Order Programs*, Figures 2 and 5. New application of
Neel Krishnaswami's rule dom to a graph of literal function references.
-/

@[expose] public section

namespace SSA.Parameters.Higher

open SSA.Ord

variable {B C : Type} {d : Nat}

/-- Untyped expressions with globally named function parameters and scoped local lets.
The function in an application can be an arbitrary computed value. -/
inductive Expr (B C : Type) : Nat → Type
  | const {d : Nat} (c : C) : Expr B C d
  | param {d : Nat} (x : Option B) : Expr B C d
  | label {d : Nat} (b : B) : Expr B C d
  | localVar {d : Nat} (i : Fin d) : Expr B C d
  | app {d : Nat} (f a : Expr B C d) : Expr B C d
  | tuple {d : Nat} (k : Nat) (fields : Fin k → Expr B C d) : Expr B C d
  | get {d : Nat} (v : Expr B C d) (i : Nat) : Expr B C d
  | let_ {d : Nat} (a : Expr B C d) (e : Expr B C (d + 1)) : Expr B C d

/-- Left names are local parameter references (LV), right names literal labels (LF).
Do not descend into a referenced function. -/
def Expr.names {d : Nat} : Expr B C d → Set (Option B ⊕ B)
  | .const _ | .localVar _ => ∅
  | .param x => {.inl x}
  | .label b => {.inr b}
  | .app f a => f.names ∪ a.names
  | .tuple _ fields => {x | ∃ i, x ∈ (fields i).names}
  | .get v _ => v.names
  | .let_ a e => a.names ∪ e.names

/-- Main is an extra entry with its own input parameter. A body can be unset. -/
structure Program (B C : Type) where
  body : Option B → Option (Expr B C 0)

namespace Program

variable (P : Program B C)

def names (n : Option B) : Set (Option B ⊕ B) :=
  match P.body n with
  | none => ∅
  | some e => e.names

/-- Edges record references even in argument position. A call through a
parameter does not introduce an edge to its dynamic destination. -/
def flow : Flow B (Option B) B where
  use n := {x | .inl x ∈ P.names n ∧ x ≠ n}
  bound n := {n}
  jump n := {b | .inr b ∈ P.names n}
  inp := ∅
  exit := ∅
  lab := id
  bound_disj := fun h h' => h.symm.trans h'
  inp_disj := fun h => h.elim
  lab_inj := Function.injective_id
  lab_exit := fun _ h => h

/-- FV of an expression, counting the environments of literal labels. -/
def support (e : Expr B C d) : Set (Option B) :=
  {x | .inl x ∈ e.names ∨ ∃ b, .inr b ∈ e.names ∧ x ∈ P.flow.live (some b)}

/-- A lexical layout of function definitions. The parameter owner must enclose
the reference, and a referenced function must be defined at an enclosing level. -/
structure Layout (D : B → Option B) : Prop where
  rooted : Flow.Rooted D
  param : ∀ n x, .inl x ∈ P.names n → x = n ∨ Flow.SAnc D x n
  label : ∀ n b, .inr b ∈ P.names n → Flow.Anc D (D b) n

def encloses (p n : Option B) : Prop := p = n ∨ P.flow.Nests p n

/-- Leißa and Griebler's antisymmetry condition. -/
def WellFormed : Prop := ∀ p n, P.encloses p n → P.encloses n p → p = n

end Program

end SSA.Parameters.Higher
