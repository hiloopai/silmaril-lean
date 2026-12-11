module

public import Silmaril.Semantics.SQLite.Relational.Schema.Resolved.Thms
public import Silmaril.Semantics.SQLite.Relational.SelectWhere.Thms

/-! Generated columns using the existing closed SELECT-WHERE scalar AST. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Resolved.Generated

open SelectWhere (Expr FunctionMeanings)

/-- Syntactic occurrences in operand order, including repeats and the
possibly skipped right operand of IFNULL. -/
def reads {Ref : Type} : Expr Ref → List Ref
  | .lit _ => []
  | .col i => [i]
  | .not x | .typeof1 x | .length1 x => reads x
  | .eq x y | .and x y | .or x y | .ifnull2 x y => reads x ++ reads y

/-- Fix scalar syntax and its dependencies. Query and trigger program
representations remain independent parameters. -/
def language {Query : Type} (arity : Query → Nat) (step : Type → Type) : Language where
  expr := Expr
  inputs := reads
  query := Query
  arity := arity
  step := step

variable {Q : Type} {arity : Q → Nat} {step : Type → Type}
  (t : Table (language arity step)) (m : FunctionMeanings)

/-- Logical value at a generated position, using a complete row lookup and
the declared column's existing bounded write coercion. Failure is distinct
from a successful SQL NULL. -/
def cell? (i : Fin t.width) (e : Expr (Fin t.width)) (row : Fin t.width → SqlValue) :
    Option SqlValue := do
  let x ← (e.eval m row).toOption
  let v ← (t.column i).type.store ValueModel.sqlValue x
  return v.val

/-- Equations on a completed row. Both storage modes contribute equations.
This relation does not check supplied cells, keys or other constraints. -/
def Satisfies (row : Fin t.width → SqlValue) : Prop :=
  ∀ i s (e : Expr (Fin t.width)), t.source i = .generated s e →
    cell? t m i e row = some (row i)

end Silmaril.SQLite.Relational.Resolved.Generated
