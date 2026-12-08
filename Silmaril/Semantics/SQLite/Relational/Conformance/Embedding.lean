module

public import Silmaril.Semantics.SQLite.Relational.Conformance.Defs
public import Silmaril.Semantics.SQLite.Relational.Executor.Catalog.Defs

/-!
# Statement-level embedding of arithmetic expressions

Thin wrappers connecting the arithmetic core's `Expr` to the existing
executor framework (`SelectResult`, `TableSchema`, `BoundExpr`).

No second evaluator is defined. All numeric operations are delegated to
the core's `Expr.evalSqlite` with parameterized `RealOps` and `FunEnv`.
Observation of results uses the core's `EvalResult.toSql?` pattern.

## Column binding

The arithmetic core's `Expr` has no column references (it models literal
expressions in `SELECT <expr>`, `INSERT VALUES (<expr>)`, etc.). For
expressions that reference columns, the caller supplies a substitution
function that resolves column names to `SqlValue` literals *before*
building the `Expr`. The `BoundExpr` structure packages this pattern.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Conformance.Embedding

open Silmaril.SQLite.Relational (SelectResult TableSchema TableRow TableSemantics ValueModel Affinity)
open Silmaril.SQLite.Relational.Arithmetic

-- ============================================================
-- § 1. Constant expression embedding
-- ============================================================

/-- A tiny `SELECT <arith_expr>` with no FROM. The result has one column
with the expression label; the value is the SQLite-mode evaluation.
Observation uses `EvalResult.toSql?` per the core's interface. -/
def selectConst (ops : RealOps) (env : FunEnv)
    (label : String) (expr : Expr) : SelectResult SqlValue :=
  ⟨label, (expr.evalSqlite ops env).toSql?⟩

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

/-- Evaluate a bound expression at a specific table row using SQLite mode.
Returns `EvalResult` for downstream observation. -/
def BoundExpr.evalAt (ops : RealOps) (env : FunEnv)
    {schema : TableSchema Affinity ExprTy}
    (bound : BoundExpr schema) (row : TableRow ValueModel.sqlValue schema) :
    EvalResult :=
  (bound.substitute row.get).evalSqlite ops env

/-- Evaluate a bound expression and produce a SQL value (or none on error),
following the `EvalResult.toSql?` observation pattern. -/
def BoundExpr.evalSqlAt (ops : RealOps) (env : FunEnv)
    {schema : TableSchema Affinity ExprTy}
    (bound : BoundExpr schema) (row : TableRow ValueModel.sqlValue schema) :
    Option SqlValue :=
  (bound.evalAt ops env row).toSql?

/-- The result of evaluating a bound expression at a matched row,
as a `SelectResult` for the executor framework. -/
def BoundExpr.resultAt (ops : RealOps) (env : FunEnv)
    {schema : TableSchema Affinity ExprTy}
    (bound : BoundExpr schema) (row : TableRow ValueModel.sqlValue schema) :
    SelectResult SqlValue :=
  ⟨bound.label, bound.evalSqlAt ops env row⟩

end Silmaril.SQLite.Relational.Conformance.Embedding
