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

## Column binding (closed arithmetic)

The arithmetic core's `Expr` has no column references (it models literal
expressions). For column-dependent expressions, `BoundExpr.substitute`
resolves schema columns to `SqlValue` literals *before* building the
`Expr`, yielding a closed (all-literal) arithmetic expression. This is
the **precomputed-literal pattern**: safe for column-independent constant
arithmetic and for single-row lookups where columns are resolved first.

## Open expressions (future integration)

For expressions where arithmetic interleaves with column lookup (e.g.
`col_a + col_b * 2`), the closed-substitution pattern is semantically
correct but structurally coarse. The typed SELECT-WHERE fragment (#9829)
provides `Relational.Select.Expr Col Lit` with `col|lit` and
`Expr.eval (lookupCol : Col → V) (interpLit : Lit → V)`. A shared
expression evaluator seam—where the SELECT-WHERE fragment's `Expr.eval`
delegates to the arithmetic core for literal interpretation and the
core's `Expr` embeds as the interpreted value—is the right integration
point. That seam is a tested follow-up after both #9797 and #9829 land
independently. This module does not import or couple to #9829.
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
