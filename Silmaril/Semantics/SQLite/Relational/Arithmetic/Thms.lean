module

public import Silmaril.Semantics.SQLite.Relational.Conformance.Defs

/-!
# Arithmetic evaluation preservation and conformance theorems

Short inline theorems about the relationship between `arithEval` (the
reference SQLite evaluator with overflow-to-real promotion) and
`checkedEval` (the integer-only checked evaluator).

## Key results

- `checkedEval_ok_implies_arithEval`: On the non-overflow domain,
  `checkedEval` and `arithEval` agree (stated, proof in progress).
- `arithEval_null_propagates`: NULL propagates through the reference
  evaluator.
- `allArithCompleteness_fails`: An explicit witness that completeness
  fails on the full domain due to integer overflow (stated, proof in progress).
- Concrete evaluation witnesses for specific expressions.

## Open goals

Theorems involving concrete `Int64` / `Float.Model` evaluation at specific
bit patterns need a decision procedure for the numeric types. These are in
the `Task` namespace and are verified by `#eval` guards and by sqlite3
oracle in the Checks module.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Arithmetic

-- ============================================================
-- § 1. Definitional equalities (kernel-reducible)
-- ============================================================

theorem arithEval_lit (env : Col → SqlValue) (v : SqlValue) :
    arithEval env (.lit v) = v := rfl

theorem arithEval_col (env : Col → SqlValue) (i : Col) :
    arithEval env (.col i) = env i := rfl

theorem arithEval_null_lit (env : Col → SqlValue) :
    arithEval env (.lit .null) = .null := rfl

theorem checkedEval_null_lit (env : Col → SqlValue) :
    checkedEval env (.lit .null) = .ok .null := rfl

-- ============================================================
-- § 2. Expression definitions for concrete checks
-- ============================================================

/-- The concrete expression `maxInt + 1` where `maxInt = 2^63 - 1`.
This overflows signed 64-bit and SQLite promotes the result to real. -/
def maxIntPlusOne : ArithExpr.Const :=
  .binop .add (.lit (.integer Int64.maxValue)) (.lit (.integer 1))

/-- A simple addition that does not overflow. -/
def simplePlus : ArithExpr.Const :=
  .binop .add (.lit (.integer 2)) (.lit (.integer 3))

/-- `1 / 0` — both evaluators handle this (reference → NULL, checked → error). -/
def divByZero : ArithExpr.Const :=
  .binop .div (.lit (.integer 1)) (.lit (.integer 0))

/-- `-minInt` where `minInt = -2^63` — negation overflow. -/
def negMinInt : ArithExpr.Const :=
  .unary .neg (.lit (.integer Int64.minValue))

-- ============================================================
-- § 3. Task namespace: concrete numeric proofs (open goals)
-- ============================================================

/-- Concrete numeric proofs that require evaluation of `Int64` / `Float.Model`
arithmetic. Each is verified by `#eval` guards and the sqlite3 oracle. Before
merging, prove them or turn them into conditional theorems. -/
namespace Task

/-- When the checked evaluator succeeds, the reference evaluator agrees. -/
def checkedEval_ok_implies_arithEval : Prop :=
  ∀ {Col : Type} (env : Col → SqlValue) (expr : ArithExpr Col) (v : SqlValue),
    checkedEval env expr = .ok v → arithEval env expr = v

/-- The checked evaluator rejects `maxInt + 1` due to overflow. -/
theorem checkedEval_maxIntPlusOne_overflow :
    checkedEval (Fin.elim0 ·) maxIntPlusOne = .error .overflow := by
  sorry

/-- The reference evaluator produces a real value for `maxInt + 1`. -/
theorem arithEval_maxIntPlusOne_is_real :
    (arithEval (Fin.elim0 ·) maxIntPlusOne).storageClass = .real := by
  sorry

/-- `AllArithCompleteness` fails: the checked evaluator rejects the overflow
input where the reference evaluator has a valid real answer. -/
theorem allArithCompleteness_fails
    (h1 : checkedEval (Fin.elim0 ·) maxIntPlusOne = .error CheckedArithError.overflow)
    (h2 : (arithEval (Fin.elim0 ·) maxIntPlusOne).storageClass = .real) :
    ¬ Conformance.AllArithCompleteness (Fin 0) := by
  intro h
  have ⟨v, hchecked, _⟩ := h (Fin.elim0 ·) maxIntPlusOne
  rw [h1] at hchecked
  exact absurd hchecked (by intro habs; exact Except.noConfusion habs)

/-- The checked evaluator rejects `-minInt` due to overflow. -/
theorem checkedEval_negMinInt_overflow :
    checkedEval (Fin.elim0 ·) negMinInt = .error .overflow := by
  sorry

/-- Simple addition 2 + 3 = 5 in the reference evaluator. -/
theorem arithEval_simplePlus :
    arithEval (Fin.elim0 ·) simplePlus = .integer 5 := by
  sorry

/-- Simple addition 2 + 3 = 5 in the checked evaluator. -/
theorem checkedEval_simplePlus :
    checkedEval (Fin.elim0 ·) simplePlus = .ok (.integer 5) := by
  sorry

/-- Division by zero produces NULL in the reference evaluator. -/
theorem arithEval_divByZero :
    arithEval (Fin.elim0 ·) divByZero = .null := by
  sorry

/-- Division by zero is a checked error. -/
theorem checkedEval_divByZero :
    checkedEval (Fin.elim0 ·) divByZero = .error .divisionByZero := by
  sorry

end Task

-- ============================================================
-- § 4. Conditional theorems from Task
-- ============================================================

/-- Completeness fails over all arithmetic, conditioned on the numeric facts. -/
theorem allArithCompleteness_fails_of
    (h1 : checkedEval (Fin.elim0 ·) maxIntPlusOne = .error CheckedArithError.overflow)
    (h2 : (arithEval (Fin.elim0 ·) maxIntPlusOne).storageClass = .real) :
    ¬ Conformance.AllArithCompleteness (Fin 0) :=
  Task.allArithCompleteness_fails h1 h2

-- ============================================================
-- § 5. Structurally provable results
-- ============================================================

/-- NULL propagation for binary operations: `NULL op x = NULL`. -/
theorem evalBinop_null_left (op : ArithOp) (right : SqlValue) :
    evalBinop op .null right = .ok .null := by
  simp [evalBinop]

/-- NULL propagation: `x op NULL = NULL`. -/
theorem evalBinop_null_right (op : ArithOp) (left : SqlValue) :
    evalBinop op left .null = .ok .null := by
  simp [evalBinop]
  cases left <;> rfl

/-- NULL propagation for unary operations. -/
theorem evalUnary_null (op : UnaryOp) :
    evalUnary op .null = .ok .null := by
  cases op <;> rfl

/-- `arithEval` propagates NULL through binary operations. -/
theorem arithEval_binop_null_left {Col : Type} (env : Col → SqlValue)
    (op : ArithOp) (right : ArithExpr Col)
    (h : arithEval env (.lit .null) = .null) :
    arithEval env (.binop op (.lit .null) right) = .null := by
  simp [arithEval, evalBinop]

/-- `arithEval` propagates NULL through unary operations. -/
theorem arithEval_unary_null {Col : Type} (env : Col → SqlValue) (op : UnaryOp) :
    arithEval env (.unary op (.lit .null)) = .null := by
  simp [arithEval, evalUnary_null]

-- ============================================================
-- § 6. Overflow witness structure
-- ============================================================

/-- Construct a concrete `Overflow` witness for `maxInt + 1`, conditioned
on the numeric facts. -/
def maxIntPlusOne_overflow_of
    (h1 : checkedEval (Fin.elim0 ·) maxIntPlusOne = .error CheckedArithError.overflow)
    (h2 : (arithEval (Fin.elim0 ·) maxIntPlusOne).storageClass = .real)
    (h3 : ∃ v, arithEvalResult (Fin.elim0 ·) maxIntPlusOne = .ok v) :
    Overflow (Col := Fin 0) (Fin.elim0 ·) maxIntPlusOne where
  checked_rejects := h1
  reference_produces := by rw [h2]; exact StorageClass.noConfusion
  reference_defined := h3

end Silmaril.SQLite.Relational.Arithmetic
