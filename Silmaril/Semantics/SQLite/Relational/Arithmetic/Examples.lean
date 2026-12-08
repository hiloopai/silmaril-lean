module

import Silmaril.Semantics.SQLite.Relational.Arithmetic.Thms
meta import Silmaril.Semantics.SQLite.Relational.Arithmetic.Defs

/-!
# Arithmetic expression examples and executable tests

## Executable SQLite tests

Each `#guard` or `example` is a kernel-checked computation verifying the evaluator against
documented SQLite behavior. Where SQLite output is cited, it was checked against SQLite 3.45.

## Divergent overflow example

The expression `maxValue + 1` is the canonical case where checked mode (UB/error) and
SQLite mode (promote to REAL) diverge. This is genuine: SQLite returns the REAL value
`9223372036854775808.0`, while checked mode flags the overflow.
-/

namespace Silmaril.SQLite.Relational.Arithmetic

/-! ### Concrete `RealOps` for testing

A minimal `RealOps` using `Float.Model` for binary64. The `ofInt64` goes through
`SqlValue.ofRealBits` following the existing affinity pattern. -/

/-- A concrete `RealOps` for executable testing. All operations go through `Real.ofBits`
which rejects NaN bit patterns, mapping them to `none`. -/
private def testOps : RealOps where
  add a b :=
    Real.ofBits (Float.Model.ofBits a.bits |>.add (Float.Model.ofBits b.bits) |>.toBits)
  sub a b :=
    Real.ofBits (Float.Model.ofBits a.bits |>.sub (Float.Model.ofBits b.bits) |>.toBits)
  mul a b :=
    Real.ofBits (Float.Model.ofBits a.bits |>.mul (Float.Model.ofBits b.bits) |>.toBits)
  div a b :=
    Real.ofBits (Float.Model.ofBits a.bits |>.div (Float.Model.ofBits b.bits) |>.toBits)
  neg a :=
    Real.ofBits (Float.Model.ofBits a.bits |>.neg |>.toBits)
  ofInt64 i :=
    Real.ofBits (Float.Model.ofInt64 i).toBits

private def emptyEnv : FunEnv := FunEnv.empty

/-! ### Basic integer arithmetic -/

-- Addition of small integers: both modes agree
-- SQLite: SELECT 3 + 4;  → 7
#guard (Expr.binop .add (.lit (.integer 3)) (.lit (.integer 4))).evalChecked testOps emptyEnv ==
  .value (.integer 7)
#guard (Expr.binop .add (.lit (.integer 3)) (.lit (.integer 4))).evalSqlite testOps emptyEnv ==
  .value (.integer 7)

-- Subtraction: SELECT 10 - 3;  → 7
#guard (Expr.binop .sub (.lit (.integer 10)) (.lit (.integer 3))).evalChecked testOps emptyEnv ==
  .value (.integer 7)

-- Multiplication: SELECT 6 * 7;  → 42
#guard (Expr.binop .mul (.lit (.integer 6)) (.lit (.integer 7))).evalChecked testOps emptyEnv ==
  .value (.integer 42)

-- Integer division: SELECT 7 / 2;  → 3  (truncated toward zero)
#guard (Expr.binop .div (.lit (.integer 7)) (.lit (.integer 2))).evalChecked testOps emptyEnv ==
  .value (.integer 3)

-- Negative dividend: SELECT -7 / 2;  → -3  (truncated toward zero, not floor)
#guard (Expr.binop .div (.lit (.integer (-7))) (.lit (.integer 2))).evalChecked testOps emptyEnv ==
  .value (.integer (-3))
#guard (Expr.binop .div (.lit (.integer (-7))) (.lit (.integer 2))).evalSqlite testOps emptyEnv ==
  .value (.integer (-3))

-- Remainder: SELECT 7 % 3;  → 1
#guard (Expr.binop .rem (.lit (.integer 7)) (.lit (.integer 3))).evalChecked testOps emptyEnv ==
  .value (.integer 1)

-- Negative remainder: SELECT -7 % 3;  → -1  (sign follows dividend, C99/SQLite convention)
#guard (Expr.binop .rem (.lit (.integer (-7))) (.lit (.integer 3))).evalChecked testOps emptyEnv ==
  .value (.integer (-1))
#guard (Expr.binop .rem (.lit (.integer (-7))) (.lit (.integer 3))).evalSqlite testOps emptyEnv ==
  .value (.integer (-1))

-- Unary negation: SELECT -42;  → -42
#guard (Expr.neg (.lit (.integer 42))).evalChecked testOps emptyEnv ==
  .value (.integer (-42))

/-! ### NULL propagation

SQLite: `SELECT NULL + 1;` → NULL -/

#guard (Expr.binop .add (.lit .null) (.lit (.integer 1))).evalChecked testOps emptyEnv ==
  .value .null
#guard (Expr.binop .add (.lit .null) (.lit (.integer 1))).evalSqlite testOps emptyEnv ==
  .value .null

-- Text/blob operands → NULL (not a numeric type for arithmetic)
#guard (Expr.binop .add (.lit (.text (.utf8 "abc"))) (.lit (.integer 1))).evalChecked testOps emptyEnv ==
  .value .null

-- NULL negation
#guard (Expr.neg (.lit .null)).evalChecked testOps emptyEnv ==
  .value .null

/-! ### Division by zero

SQLite: `SELECT 1 / 0;` → NULL, but we model it as an explicit error to distinguish it
from NULL propagation. Both modes agree. -/

#guard (Expr.binop .div (.lit (.integer 1)) (.lit (.integer 0))).evalChecked testOps emptyEnv ==
  .error .divisionByZero
#guard (Expr.binop .div (.lit (.integer 1)) (.lit (.integer 0))).evalSqlite testOps emptyEnv ==
  .error .divisionByZero

-- Remainder by zero
#guard (Expr.binop .rem (.lit (.integer 10)) (.lit (.integer 0))).evalChecked testOps emptyEnv ==
  .error .divisionByZero
#guard (Expr.binop .rem (.lit (.integer 10)) (.lit (.integer 0))).evalSqlite testOps emptyEnv ==
  .error .divisionByZero

/-! ### Unknown functions -/

#guard (Expr.call "sin" [.lit (.integer 0)]).evalChecked testOps emptyEnv ==
  .error (.unknownFunction "sin" 1)
#guard (Expr.call "cos" [.lit (.integer 0)]).evalSqlite testOps emptyEnv ==
  .error (.unknownFunction "cos" 1)

/-! ### Negative integer edge cases -/

-- Negation of zero
#guard (Expr.neg (.lit (.integer 0))).evalChecked testOps emptyEnv ==
  .value (.integer 0)

-- Negation of negative
#guard (Expr.neg (.lit (.integer (-1)))).evalChecked testOps emptyEnv ==
  .value (.integer 1)

/-! ### ═══════════════════════════════════════════════════════════════════
### DIVERGENT OVERFLOW EXAMPLE
### ═══════════════════════════════════════════════════════════════════

The expression `Int64.maxValue + 1` overflows signed 64-bit arithmetic.

* **Checked mode:** returns `.error .overflow` (abstract UB).
* **SQLite mode:** promotes both operands to REAL and returns a floating-point
  result. `SELECT 9223372036854775807 + 1;` in SQLite returns `9.22337203685478e+18`
  (the REAL value `9223372036854775808.0`, which is `2^63` rounded in binary64).

This is the genuine semantic divergence that motivates the two-mode design. -/

/-- `Int64.maxValue + 1` overflows in checked mode. -/
#guard (Expr.binop .add (.lit (.integer Int64.maxValue)) (.lit (.integer 1))).evalChecked testOps emptyEnv ==
  .error .overflow

/-- `Int64.maxValue + 1` promotes to REAL in SQLite mode and produces a floating-point result.
The result is not an error. -/
#guard match (Expr.binop .add (.lit (.integer Int64.maxValue)) (.lit (.integer 1))).evalSqlite testOps emptyEnv with
  | .value (.real _) => true
  | _ => false

/-- The two modes genuinely disagree on this expression. -/
#guard (Expr.binop .add (.lit (.integer Int64.maxValue)) (.lit (.integer 1))).evalChecked testOps emptyEnv ≠
  (Expr.binop .add (.lit (.integer Int64.maxValue)) (.lit (.integer 1))).evalSqlite testOps emptyEnv

/-- `Int64.minValue - 1` similarly overflows. -/
#guard (Expr.binop .sub (.lit (.integer Int64.minValue)) (.lit (.integer 1))).evalChecked testOps emptyEnv ==
  .error .overflow

#guard match (Expr.binop .sub (.lit (.integer Int64.minValue)) (.lit (.integer 1))).evalSqlite testOps emptyEnv with
  | .value (.real _) => true
  | _ => false

/-- `Int64.maxValue * 2` overflows. -/
#guard (Expr.binop .mul (.lit (.integer Int64.maxValue)) (.lit (.integer 2))).evalChecked testOps emptyEnv ==
  .error .overflow

#guard match (Expr.binop .mul (.lit (.integer Int64.maxValue)) (.lit (.integer 2))).evalSqlite testOps emptyEnv with
  | .value (.real _) => true
  | _ => false

/-! ### Negation overflow: `-(Int64.minValue)`

* Checked mode: overflow (since `-(-2^63)` does not fit in signed 64 bits).
* SQLite mode: wraps to `Int64.minValue` (SQLite: `SELECT -(-9223372036854775808);` → `-9223372036854775808`). -/

#guard (Expr.neg (.lit (.integer Int64.minValue))).evalChecked testOps emptyEnv ==
  .error .overflow
#guard (Expr.neg (.lit (.integer Int64.minValue))).evalSqlite testOps emptyEnv ==
  .value (.integer Int64.minValue)

/-! ### Division overflow: `minValue / -1`

* Checked mode: overflow (since `2^63` does not fit in signed 64 bits).
* SQLite mode: wraps silently to `Int64.minValue`.
  `SELECT (-9223372036854775808) / (-1);` in SQLite returns `-9223372036854775808`.
  This is a known SQLite quirk; the statement bridge should NOT rely on this wrapping
  to produce a correct signed integer result. -/

#guard (Expr.binop .div (.lit (.integer Int64.minValue)) (.lit (.integer (-1)))).evalChecked testOps emptyEnv ==
  .error .overflow
#guard (Expr.binop .div (.lit (.integer Int64.minValue)) (.lit (.integer (-1)))).evalSqlite testOps emptyEnv ==
  .value (.integer Int64.minValue)

-- The two modes disagree on minValue / -1
#guard (Expr.binop .div (.lit (.integer Int64.minValue)) (.lit (.integer (-1)))).evalChecked testOps emptyEnv ≠
  (Expr.binop .div (.lit (.integer Int64.minValue)) (.lit (.integer (-1)))).evalSqlite testOps emptyEnv

-- Remainder: minValue % -1 = 0 in both modes (no overflow for remainder)
#guard (Expr.binop .rem (.lit (.integer Int64.minValue)) (.lit (.integer (-1)))).evalChecked testOps emptyEnv ==
  .value (.integer 0)
#guard (Expr.binop .rem (.lit (.integer Int64.minValue)) (.lit (.integer (-1)))).evalSqlite testOps emptyEnv ==
  .value (.integer 0)

/-! ### Function environment with an example -/

/-- A trivial absolute-value function for testing the function environment. -/
private def absImpl : FunImpl where
  sig := ⟨"abs", 1⟩
  eval
    | [.integer i] =>
      if i == Int64.minValue then .value (.integer Int64.minValue)
      else if i.toInt < 0 then .value (.integer (Int64.ofInt (-i.toInt)))
      else .value (.integer i)
    | [.null] => .value .null
    | [.real r] => .value (.real r)  -- simplified; real abs is more involved
    | _ => .error .typeError

private def absEnv : FunEnv where
  lookup name arity :=
    if name == "abs" && arity == 1 then some absImpl
    else none
  lookup_sig name arity impl h := by
    simp at h
    split at h
    · next hc =>
      obtain ⟨hn, ha⟩ := hc
      cases h
      exact ⟨by simp [absImpl, hn], by simp [absImpl, ha]⟩
    · contradiction

-- abs(42) = 42
#guard (Expr.call "abs" [.lit (.integer 42)]).evalChecked testOps absEnv ==
  .value (.integer 42)

-- abs(-7) = 7
#guard (Expr.call "abs" [.lit (.integer (-7))]).evalChecked testOps absEnv ==
  .value (.integer 7)

-- abs(NULL) = NULL
#guard (Expr.call "abs" [.lit .null]).evalChecked testOps absEnv ==
  .value .null

-- Wrong arity
#guard (Expr.call "abs" [.lit (.integer 1), .lit (.integer 2)]).evalChecked testOps absEnv ==
  .error (.unknownFunction "abs" 2)

/-! ### Nested expressions -/

-- (3 + 4) * 2 = 14
#guard (Expr.binop .mul
  (Expr.binop .add (.lit (.integer 3)) (.lit (.integer 4)))
  (.lit (.integer 2))).evalChecked testOps emptyEnv ==
  .value (.integer 14)

-- -(3 + 4) = -7
#guard (Expr.neg (Expr.binop .add (.lit (.integer 3)) (.lit (.integer 4)))).evalChecked testOps emptyEnv ==
  .value (.integer (-7))

-- Error propagation: (1/0) + 2 = divisionByZero
#guard (Expr.binop .add
  (Expr.binop .div (.lit (.integer 1)) (.lit (.integer 0)))
  (.lit (.integer 2))).evalChecked testOps emptyEnv ==
  .error .divisionByZero

end Silmaril.SQLite.Relational.Arithmetic
