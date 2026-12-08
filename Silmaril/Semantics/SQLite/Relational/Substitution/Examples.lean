module

import Silmaril.Semantics.SQLite.Relational.Substitution.Thms

/-!
# Worked examples for the substitution laws

## Example 1: Repeated same parameter

A SELECT-WHERE with the *same* parameter used twice in the WHERE clause:

  `SELECT name, age FROM users WHERE age >= ?age AND age <= ?age + 10`

This exercises the law with a duplicated parameter and verifies that
simultaneous substitution (which replaces both occurrences atomically)
agrees with parameterized evaluation.

## Example 2: Type-checked binding against SQLite

A binding of an integer parameter checked against SQLite's type system,
demonstrating that the closed literal is a typed SqlValue, not a rendered
SQL token.

## Example 3: Division by zero (SQLite NULL semantics)

Demonstrates the law when the WHERE predicate encounters division by zero.
SQLite returns NULL (not an error), and the NULL comparison discards the
row. Both evaluation strategies agree on this path.
-/

namespace Silmaril.SQLite.Relational.Substitution.Examples

open Silmaril.SQLite.Relational (SqlValue)
open Silmaril.SQLite.Relational.Substitution

-- ============================================================
-- § 1. Parameter name type for examples
-- ============================================================

/-- A small parameter name type for the examples. -/
inductive ParamName where
  | age
  | minScore
  deriving DecidableEq, Repr

-- ============================================================
-- § 2. Example 1: Repeated same parameter (age >= ?age AND age <= ?age + 10)
-- ============================================================

/-- The column reference for `age`. -/
def ageCol : ColumnRef := ⟨none, "age"⟩

/-- The column reference for `name`. -/
def nameCol : ColumnRef := ⟨none, "name"⟩

/-- `age >= ?age` -/
def ageGeParam : Expr ParamName :=
  .comp .ge (.column ageCol) (.param .age)

/-- `?age + 10` — the same parameter in an arithmetic context. -/
def agePlusTen : Expr ParamName :=
  .arith .add (.param .age) (.litValue (.integer 10))

/-- `age <= ?age + 10` -/
def ageLeParamPlusTen : Expr ParamName :=
  .comp .le (.column ageCol) agePlusTen

/-- `age >= ?age AND age <= ?age + 10` — parameter `age` appears twice. -/
def ageRangePredicate : Expr ParamName :=
  .logic .and ageGeParam ageLeParamPlusTen

/-- The full SELECT-WHERE statement.
   `SELECT name, age FROM users WHERE age >= ?age AND age <= ?age + 10` -/
def ageRangeQuery : SelectWhere ParamName :=
  { tableName := "users"
    columns := ["name", "age"]
    «where» := some ⟨ageRangePredicate⟩ }

/-- Environment binding: age = 25. -/
def ageEnv : Env ParamName
  | .age => .integer 25
  | .minScore => .integer 0

/-- After closing, the predicate has no parameters: `age >= 25 AND age <= 35`. -/
example : ageRangePredicate.close ageEnv =
    .logic .and
      (.comp .ge (.column ageCol) (.litValue (.integer 25)))
      (.comp .le (.column ageCol)
        (.arith .add (.litValue (.integer 25)) (.litValue (.integer 10)))) := rfl

/-- The statement-level law: `close` then `eval` = `evalParameterized` directly. -/
example (db : DbSnapshot) :
    (ageRangeQuery.close ageEnv).eval db = ageRangeQuery.evalParameterized ageEnv db :=
  eval_close_selectWhere ageEnv db ageRangeQuery

/-- The expression-level law on the repeated-parameter predicate. -/
example (row : RowEnv) :
    (ageRangePredicate.close ageEnv).eval row =
    ageRangePredicate.evalParameterized ageEnv row :=
  eval_close_eq_evalParameterized ageEnv row ageRangePredicate

-- ============================================================
-- § 3. Example 2: Typed binding (parameter as SqlValue, not SQL text)
-- ============================================================

/-- A predicate with a text parameter: `name = ?name`.
   The parameter binds to `SqlValue.text`, not to a SQL string token.
   There is no quoting, escaping, or SQL injection surface. -/
def nameEqParam : Expr (Option String) :=
  .comp .eq (.column nameCol) (.param (some "Alice"))

/-- Binding maps the parameter to a typed text value. -/
def nameEnv : Env (Option String)
  | some s => .text ⟨.utf8, s.toUTF8⟩
  | none => .null

/-- After closing, the literal is a typed `SqlValue.text`, not SQL tokens. -/
example : nameEqParam.close nameEnv =
    .comp .eq (.column nameCol)
      (.litValue (.text ⟨.utf8, "Alice".toUTF8⟩)) := rfl

-- ============================================================
-- § 4. Example 3: Division by zero returns NULL (SQLite semantics)
-- ============================================================

/-- A predicate with a division: `?minScore / 0 = 1`.
   SQLite returns NULL for integer division by zero. The comparison
   NULL = 1 evaluates to NULL (three-valued), so the predicate discards
   the row — no runtime error. -/
def divByZeroPred : Expr ParamName :=
  .comp .eq (.arith .div (.param .minScore) (.litValue (.integer 0))) (.litValue (.integer 1))

/-- Both evaluation strategies agree, including the NULL division path. -/
example (row : RowEnv) :
    (divByZeroPred.close ageEnv).eval row =
    divByZeroPred.evalParameterized ageEnv row :=
  eval_close_eq_evalParameterized ageEnv row divByZeroPred

-- ============================================================
-- § 5. Example 4: NULL predicate behavior
-- ============================================================

/-- `IS NULL` check: `?age IS NULL` where the parameter is bound to 25 (not null). -/
def isNullPred : Expr ParamName :=
  .isNull (.param .age)

/-- Both sides agree on IS NULL evaluation. -/
example (row : RowEnv) :
    (isNullPred.close ageEnv).eval row =
    isNullPred.evalParameterized ageEnv row :=
  eval_close_eq_evalParameterized ageEnv row isNullPred

-- ============================================================
-- § 6. Example 5: Rename + eval commutation
-- ============================================================

/-- A simple rename: map `age` → `minScore`, showing the law composes. -/
def swapAgeToMin : ParamName → ParamName
  | .age => .minScore
  | .minScore => .minScore

/-- Environment consistent with the rename. -/
def minScoreEnv : Env ParamName
  | .age => .integer 0
  | .minScore => .integer 25

/-- The environments are compatible: `minScoreEnv ∘ swapAgeToMin = ageEnv` for the
   parameter that matters. This demonstrates the rename+eval law. -/
example (row : RowEnv) :
    (ageGeParam.rename swapAgeToMin).evalParameterized minScoreEnv row =
    ageGeParam.evalParameterized (minScoreEnv ∘ swapAgeToMin) row := by
  rfl

-- ============================================================
-- § 7. Example 6: Inject round trip
-- ============================================================

/-- A closed expression injected and then closed returns to itself. -/
def closedLit : ClosedExpr := .litValue (.integer 42)

example : (Expr.inject (P := ParamName) closedLit).close ageEnv = closedLit :=
  close_inject closedLit ageEnv

end Silmaril.SQLite.Relational.Substitution.Examples
