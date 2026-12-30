module

public import Silmaril.Semantics.SQLite.Relational.Substitution.Defs

/-!
# Bounded integer addition after parsing

The inputs are trees of values. SQL text and literal spellings are outside these
claims (`Substitution.Expr.litValue`). SQLite 3.54.1 uses floating point on
integer overflow (`lang_expr.html` lines 2564–2567). `Substitution.sqlArith`
uses `Int64` addition. The bounds below exclude overflow at every step.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Addition

open Substitution

/-- `BoundedSum e z` describes both the allowed tree and its mathematical value.
Each rule checks inclusive bounds in `Int` after converting literals with `Int64.toInt`.
For #9466 keep the automatic `Int64` upper bound and the sum's lower bound implied by its children.
-/
inductive BoundedSum : ClosedExpr → Int → Prop where
  | lit (n : Int64) (lo : 0 ≤ n.toInt) (hi : n.toInt ≤ 9223372036854775807) :
      BoundedSum (.litValue (.integer n)) n.toInt
  | add {l r : ClosedExpr} {x y : Int} (left : BoundedSum l x) (right : BoundedSum r y)
      (lo : 0 ≤ x + y) (hi : x + y ≤ 9223372036854775807) :
      BoundedSum (.arith .add l r) (x + y)

/-- Row result for a single scalar SELECT without FROM. Evaluate on the one
empty input row (SQLite 3.54.1 `lang_select.html` lines 11101–11103 and 11276–11286)
with `Substitution.ClosedExpr.eval`. Preserve any error via `Except.bind`. -/
def selectOne (e : ClosedExpr) : Except EvalError (List (List SqlValue)) := do
  let v ← ClosedExpr.eval (fun _ => none) e
  return [[v]]

/-- Proved by `eval_exact`. The existing evaluator `Substitution.ClosedExpr.eval`
returns the same exact INTEGER in every row environment. -/
def Task.evalExact : Prop :=
  ∀ (e : ClosedExpr) (z : Int), BoundedSum e z →
    ∃ n : Int64, n.toInt = z ∧ ∀ row : RowEnv, ClosedExpr.eval row e = .ok (.integer n)

/-- Proved by `select_exact`. The single cell returned by `selectOne` contains
an INTEGER whose mathematical value is the exact sum. -/
def Task.selectExact : Prop :=
  ∀ (e : ClosedExpr) (z : Int), BoundedSum e z →
    ∃ n : Int64, n.toInt = z ∧ selectOne e = .ok [[.integer n]]

end Silmaril.SQLite.Relational.Addition
