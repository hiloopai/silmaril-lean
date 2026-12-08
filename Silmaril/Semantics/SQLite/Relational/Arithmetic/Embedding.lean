module

public import Silmaril.Semantics.SQLite.Relational.Arithmetic.Defs
public import Silmaril.Semantics.SQLite.Relational.Executor.Catalog.Defs

/-!
# Arithmetic expression embedding into the executor framework

Thin wrappers connecting the arithmetic expression core (`Expr`, `evalChecked`,
`evalSqlite`, `RealOps`, `FunEnv`) to the existing executor framework
(`SelectResult`, `TableSchema`, `BoundExpr`).

## Design

This module does not define its own evaluator or overflow detection. All
numeric operations are delegated to the arithmetic core. The embedding
concerns are:

1. **`selectConst`**: wraps a constant `Expr` as a `SelectResult` by
   evaluating it in SQLite mode at the empty environment.

2. **`BoundExpr`**: pairs a constant `Expr` with a column-substitution
   function for evaluation against table rows.

3. **`Overflow`**: a witness that an expression triggers the
   checked/SQLite divergence—checked mode says `.overflow`, SQLite mode
   produces a real-valued result.

## Column binding

The arithmetic core's `Expr` has no column references (it models literal
expressions in `SELECT <expr>`, `INSERT VALUES (<expr>)`, etc.). For
expressions that reference columns, the caller supplies a substitution
function `col_env : Col → SqlValue` that resolves column names to values
*before* building the `Expr`. The `BoundExpr` structure packages this
pattern.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Arithmetic.Embedding

open Silmaril.SQLite.Relational (SelectResult TableSchema TableRow TableSemantics ValueModel Affinity)

-- ============================================================
-- § 1. Constant expression embedding
-- ============================================================

/-- A tiny `SELECT <arith_expr>` with no FROM. The result has one column with
the expression label; the value is the SQLite-mode evaluation at the empty
row. This connects arithmetic expressions to the existing `SelectResult` type.

The `RealOps` and `FunEnv` are parameterized so the caller chooses the
concrete IEEE 754 model and available functions. -/
def selectConst (ops : RealOps) (env : FunEnv)
    (label : String) (expr : Expr) : SelectResult SqlValue :=
  let result := expr.evalSqlite ops env
  ⟨label, result.toSql?⟩

-- ============================================================
-- § 2. Column-bound expressions
-- ============================================================

variable {ExprTy : Type}

/-- An arithmetic expression bound to a column in a known table schema.
The `substitute` function resolves schema columns to `SqlValue` literals,
yielding a constant `Expr` that the arithmetic core can evaluate. -/
structure BoundExpr (schema : TableSchema Affinity ExprTy) where
  /-- Build a constant `Expr` from a row's column values. -/
  substitute : (schema.Index → SqlValue) → Expr
  /-- Display label for the result column. -/
  label : String

/-- Evaluate a bound expression at a specific table row using SQLite mode. -/
def BoundExpr.evalAt (ops : RealOps) (env : FunEnv)
    {schema : TableSchema Affinity ExprTy}
    (bound : BoundExpr schema) (row : TableRow ValueModel.sqlValue schema) :
    EvalResult :=
  (bound.substitute row.get).evalSqlite ops env

/-- Evaluate a bound expression and produce a SQL value (or none on error). -/
def BoundExpr.evalSqlAt (ops : RealOps) (env : FunEnv)
    {schema : TableSchema Affinity ExprTy}
    (bound : BoundExpr schema) (row : TableRow ValueModel.sqlValue schema) :
    Option SqlValue :=
  (bound.evalAt ops env row).toSql?

/-- The result of evaluating a bound expression at a matched row. -/
def BoundExpr.resultAt (ops : RealOps) (env : FunEnv)
    {schema : TableSchema Affinity ExprTy}
    (bound : BoundExpr schema) (row : TableRow ValueModel.sqlValue schema) :
    SelectResult SqlValue :=
  ⟨bound.label, bound.evalSqlAt ops env row⟩

-- ============================================================
-- § 3. Overflow witness
-- ============================================================

/-- A concrete witness that evaluation of an expression triggers the
checked/SQLite divergence: checked mode reports overflow while SQLite
mode produces a real-valued result. This is the observable gap between
a verification tool that conservatively stays in the integer domain and
SQLite's actual behavior.

The witness is parameterized by `RealOps` and `FunEnv` since both
evaluators are. -/
structure Overflow (ops : RealOps) (env : FunEnv) (expr : Expr) where
  /-- The checked evaluator rejects with an overflow error. -/
  checked_rejects : expr.evalChecked ops env = .error .overflow
  /-- The SQLite evaluator produces a real value. -/
  sqlite_produces_real : ∃ r, expr.evalSqlite ops env = .value (.real r)
  /-- The SQLite evaluator does not error. -/
  sqlite_defined : ∃ v, expr.evalSqlite ops env = .value v

/-- An `Overflow` witness implies the non-overflow predicate does NOT hold. -/
theorem overflow_implies_not_noOverflow {ops : RealOps} {env : FunEnv} {expr : Expr}
    (w : Overflow ops env expr) : ¬ expr.noOverflow ops env := by
  intro hno
  have := eval_agree_of_noOverflow ops env expr hno
  rw [w.checked_rejects] at this
  obtain ⟨v, hv⟩ := w.sqlite_defined
  rw [hv] at this
  exact absurd this (by intro h; exact EvalResult.noConfusion h)

end Silmaril.SQLite.Relational.Arithmetic.Embedding
