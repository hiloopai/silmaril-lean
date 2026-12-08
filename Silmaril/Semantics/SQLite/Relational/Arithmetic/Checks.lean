module

public import Silmaril.Semantics.SQLite.Relational.Conformance.Thms

/-!
# Arithmetic evaluation checks against sqlite3

Evaluation guards confirming that the Lean arithmetic evaluator (`arithEval`)
agrees with sqlite3 on specific expressions. Each `#eval` guard runs the
evaluator and compares against the expected result. The expected values come
from running the expressions against sqlite3 version 3.46.1.

## Checked expressions (all SELECT with no FROM)

| Expression                            | sqlite3 result | type    |
|---------------------------------------|----------------|---------|
| `SELECT 2 + 3`                        | 5              | integer |
| `SELECT 9223372036854775807 + 1`      | 9.2234e+18     | real    |
| `SELECT 1 / 0`                        | NULL           | null    |
| `SELECT 7 / 2`                        | 3              | integer |
| `SELECT 7 % 2`                        | 1              | integer |
| `SELECT -(-9223372036854775808)`       | 9.2234e+18     | real    |
| `SELECT NULL + 1`                     | NULL           | null    |

## sqlite3 cross-reference transcript

```
$ sqlite3 :memory: "SELECT 2 + 3, typeof(2 + 3)"
-- 5|integer
$ sqlite3 :memory: "SELECT 9223372036854775807 + 1, typeof(9223372036854775807 + 1)"
-- 9.22337203685478e+18|real
$ sqlite3 :memory: "SELECT 1/0, typeof(1/0)"
-- |null
$ sqlite3 :memory: "SELECT 7/2, typeof(7/2)"
-- 3|integer
$ sqlite3 :memory: "SELECT 7 % 2, typeof(7 % 2)"
-- 1|integer
$ sqlite3 :memory: "SELECT -(-9223372036854775808), typeof(-(-9223372036854775808))"
-- 9.22337203685478e+18|real
$ sqlite3 :memory: "SELECT NULL + 1, typeof(NULL + 1)"
-- |null
```
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Arithmetic.Checks

open Silmaril.SQLite.Relational (SqlValue StorageClass)

-- ============================================================
-- § 1. #eval guards — runtime verification of concrete evaluations
-- ============================================================

/-- Verify 2 + 3 = integer 5 -/
#eval do
  let result := arithEval (Fin.elim0 ·) simplePlus
  guard (result == .integer 5) <|> panic! "simplePlus: expected integer 5"

/-- Verify maxInt + 1 → real (overflow promotion) -/
#eval do
  let result := arithEval (Fin.elim0 ·) maxIntPlusOne
  guard (result.storageClass == .real) <|> panic! "maxIntPlusOne: expected real"

/-- Verify checked evaluator rejects maxInt + 1 as overflow -/
#eval do
  let result := checkedEval (Fin.elim0 ·) maxIntPlusOne
  guard (result == .error .overflow) <|> panic! "maxIntPlusOne checked: expected overflow"

/-- Verify 1 / 0 → NULL -/
#eval do
  let result := arithEval (Fin.elim0 ·) divByZero
  guard (result == .null) <|> panic! "divByZero: expected null"

/-- Verify checked evaluator sees divisionByZero -/
#eval do
  let result := checkedEval (Fin.elim0 ·) divByZero
  guard (result == .error .divisionByZero) <|> panic! "divByZero checked: expected divisionByZero"

/-- Verify negation overflow: -minInt → real -/
#eval do
  let result := arithEval (Fin.elim0 ·) negMinInt
  guard (result.storageClass == .real) <|> panic! "negMinInt: expected real"

/-- Verify checked evaluator rejects -minInt as overflow -/
#eval do
  let result := checkedEval (Fin.elim0 ·) negMinInt
  guard (result == .error .overflow) <|> panic! "negMinInt checked: expected overflow"

-- ============================================================
-- § 2. Additional arithmetic checks
-- ============================================================

private def sevenDivTwo : ArithExpr.Const :=
  .binop .div (.lit (.integer 7)) (.lit (.integer 2))

/-- Verify 7 / 2 = integer 3 (truncation) -/
#eval do
  let result := arithEval (Fin.elim0 ·) sevenDivTwo
  guard (result == .integer 3) <|> panic! "sevenDivTwo: expected integer 3"

private def sevenModTwo : ArithExpr.Const :=
  .binop .mod (.lit (.integer 7)) (.lit (.integer 2))

/-- Verify 7 % 2 = integer 1 -/
#eval do
  let result := arithEval (Fin.elim0 ·) sevenModTwo
  guard (result == .integer 1) <|> panic! "sevenModTwo: expected integer 1"

private def nullPlusOne : ArithExpr.Const :=
  .binop .add (.lit .null) (.lit (.integer 1))

/-- Verify NULL + 1 = NULL -/
#eval do
  let result := arithEval (Fin.elim0 ·) nullPlusOne
  guard (result == .null) <|> panic! "nullPlusOne: expected null"

/-- Verify checked evaluator agrees on NULL propagation -/
#eval do
  let result := checkedEval (Fin.elim0 ·) nullPlusOne
  guard (result == .ok .null) <|> panic! "nullPlusOne checked: expected ok null"

-- ============================================================
-- § 3. Multiplication overflow
-- ============================================================

private def maxIntTimesTwo : ArithExpr.Const :=
  .binop .mul (.lit (.integer Int64.maxValue)) (.lit (.integer 2))

/-- Verify maxInt * 2 → real (overflow, matches sqlite3) -/
#eval do
  let result := arithEval (Fin.elim0 ·) maxIntTimesTwo
  guard (result.storageClass == .real) <|> panic! "maxIntTimesTwo: expected real"

-- ============================================================
-- § 4. Write-position embedding check
-- ============================================================

/-- Verify that `selectConst` wraps correctly for a tiny SELECT. -/
#eval do
  let result := selectConst "expr" simplePlus
  guard (result.label == "expr") <|> panic! "selectConst: wrong label"
  guard (result.cell == some (.integer 5)) <|> panic! "selectConst: wrong cell"

-- ============================================================
-- § 5. Structural proofs (kernel-checked, no native_decide)
-- ============================================================

/-- NULL literal evaluates to null in both evaluators. -/
example : arithEval (Fin.elim0 ·) (.lit .null : ArithExpr.Const) = .null := rfl
example : checkedEval (Fin.elim0 ·) (.lit .null : ArithExpr.Const) = .ok .null := rfl

/-- The counterexample is correctly classified. -/
example : Conformance.classifyFailure .overflow = .overflow := rfl
example : Conformance.classifyFailure .nonIntegerOperand = .syntactic := rfl

end Silmaril.SQLite.Relational.Arithmetic.Checks
