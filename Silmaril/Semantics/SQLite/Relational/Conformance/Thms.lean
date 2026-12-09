module

public import Silmaril.Semantics.SQLite.Relational.Conformance.Defs
public import Silmaril.Semantics.SQLite.Relational.Arithmetic.Thms

/-!
# Arithmetic conformance theorems

Theorems connecting the conformance predicates to the arithmetic core's
`eval_agree_of_noOverflow`. All proofs wrap or compose the core's
theorems; no second evaluator is introduced.

## Key results

- `non_overflow_agreement`: `NonOverflowAgreement` follows from the core's
  `eval_agree_of_noOverflow`.
- `non_overflow_subset_all`: the non-overflow domain is a subset of the
  full domain.
- `checked_value_eq_sqlite_of_noOverflow`: when `noOverflow` holds and
  checked mode produces a value, SQLite mode agrees.
- `overflow_not_typeError`, `typeError_not_overflow`,
  `overflow_not_divisionByZero`: failure sources are distinct.

## Stability under core edge-case corrections

These theorems are parameterized by `RealOps`/`FunEnv`/`Expr`/`EvalResult`
and do not depend on specific evaluation outcomes at boundary values
(`minValue / -1`, `-(minValue)`, etc.). The core owner is correcting
those edge cases; when corrections land, this layer needs no changes.

## What is NOT here

Conditional completeness-failure theorems (e.g. "if checked rejects
maxValue+1 as overflow and sqlite produces a real, then
AllArithCompleteness is false") are omitted because their hypotheses
are concrete evaluation facts that cannot currently be kernel-proven
without `native_decide`. The core's Examples module provides executable
`#guard` evidence for the divergence. When the core stabilizes and a
kernel-compatible decision procedure is available, the completeness
failure can be stated as a proper theorem.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Conformance

open Silmaril.SQLite.Relational.Arithmetic

-- ============================================================
-- § 1. Non-overflow agreement from the core
-- ============================================================

/-- `NonOverflowAgreement` follows directly from `eval_agree_of_noOverflow`. -/
theorem non_overflow_agreement (ops : RealOps) (env : FunEnv) :
    NonOverflowAgreement ops env :=
  fun expr h => eval_agree_of_noOverflow ops env expr h

/-- If the non-overflow predicate holds and checked mode produces a value,
then SQLite mode produces the same value (immediate from agreement). -/
theorem checked_value_eq_sqlite_of_noOverflow (ops : RealOps) (env : FunEnv)
    (expr : Expr) (v : NumericValue)
    (hno : expr.noOverflow ops env)
    (hchecked : expr.evalChecked ops env = .value v) :
    expr.evalSqlite ops env = .value v := by
  rw [← eval_agree_of_noOverflow ops env expr hno]
  exact hchecked

/-- If the non-overflow predicate holds and checked mode produces an error,
then SQLite mode produces the same error (immediate from agreement). -/
theorem checked_error_eq_sqlite_of_noOverflow (ops : RealOps) (env : FunEnv)
    (expr : Expr) (e : ArithError)
    (hno : expr.noOverflow ops env)
    (hchecked : expr.evalChecked ops env = .error e) :
    expr.evalSqlite ops env = .error e := by
  rw [← eval_agree_of_noOverflow ops env expr hno]
  exact hchecked

-- ============================================================
-- § 2. Domain relationships
-- ============================================================

/-- The non-overflow domain is a subset of the full domain. -/
theorem non_overflow_subset_all (ops : RealOps) (env : FunEnv)
    (expr : Expr) :
    NonOverflowDomain ops env expr → AllArithDomain expr :=
  fun _ => trivial

-- ============================================================
-- § 3. Failure source distinctness
-- ============================================================

/-- An overflow failure is *not* a type-error limitation. -/
theorem overflow_not_typeError :
    classifyFailure .overflow ≠ .typeError := by
  intro h; exact FailureSource.noConfusion h

/-- A type-error failure is *not* an overflow gap. -/
theorem typeError_not_overflow :
    classifyFailure .typeError ≠ .overflow := by
  intro h; exact FailureSource.noConfusion h

/-- An overflow failure is *not* a division-by-zero error. -/
theorem overflow_not_divisionByZero :
    classifyFailure .overflow ≠ .divisionByZero := by
  intro h; exact FailureSource.noConfusion h

end Silmaril.SQLite.Relational.Conformance
