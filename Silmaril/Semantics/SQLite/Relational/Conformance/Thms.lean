module

public import Silmaril.Semantics.SQLite.Relational.Conformance.Defs
public import Silmaril.Semantics.SQLite.Relational.Arithmetic.Thms

/-!
# Conformance implications and scoped equivalence

This module proves the relationships between the conformance predicates
defined in `Conformance.Defs` and the arithmetic evaluation layer from
the sibling arithmetic core.

## Key results

- `agreement_implies_soundness`: Agreement subsumes soundness.
- `agreement_implies_completeness`: Agreement subsumes completeness.
- `det_soundness_to_relational`: Deterministic soundness lifts to the
  relational (nondeterministic) predicate.
- `scoped_equivalence_non_overflow`: The core's `eval_agree_of_noOverflow`
  directly gives checked/sqlite equality on the non-overflow domain.
- `allArithCompleteness_fails_of`: Explicit witness that `AllArithCompleteness`
  does not hold.
- `FailureSource` classification of `ArithError` distinguishes overflow
  (the conformance gap) from other error kinds.

## Stability under core edge-case corrections

The conformance predicates and theorems here are parameterized by the core's
`RealOps`, `FunEnv`, `Expr`, `EvalResult`, and `eval_agree_of_noOverflow`.
They do not depend on specific evaluation outcomes at boundary values
(`minValue / -1`, `-(minValue)`, etc.). The core owner is correcting those
edge cases to match actual sqlite3 behavior (overflow → real promotion, not
wrapping); when those corrections land, the conformance layer needs no changes.

The canonical counterexample (`overflowExpr = maxValue + 1`) is non-controversial:
both the current core and actual sqlite3 agree that checked mode overflows and
SQLite mode promotes to real.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Conformance

open Silmaril.SQLite.Relational.Arithmetic

-- ============================================================
-- § 1. Generic implications between predicates
-- ============================================================

/-- Soundness and completeness each follow from agreement. -/
theorem agreement_implies_soundness {DB Query Result : Type*}
    {domain : Domain DB Query} {impl spec : QueryRel DB Query Result}
    (h : Agreement domain impl spec) : Soundness domain impl spec :=
  h.soundness

theorem agreement_implies_completeness {DB Query Result : Type*}
    {domain : Domain DB Query} {impl spec : QueryRel DB Query Result}
    (h : Agreement domain impl spec) : Completeness domain impl spec :=
  h.completeness

/-- A deterministic soundness result lifts to the relational formulation. -/
theorem det_soundness_to_relational {DB Query Result : Type*} [DecidableEq Result]
    {domain : Domain DB Query} {impl spec : DB → Query → Result}
    (h : DetSoundness domain impl spec) :
    Soundness domain (QueryRel.ofTotal impl) (QueryRel.ofTotal spec) where
  reachable := by
    obtain ⟨db, query, hdom⟩ := h.reachable
    exact ⟨db, query, impl db query, hdom, rfl⟩
  sound db query result hdom himpl := by
    simp [QueryRel.ofTotal] at himpl ⊢
    rw [← himpl, h.sound db query hdom]

-- ============================================================
-- § 2. Non-overflow agreement from the arithmetic core
-- ============================================================

/-- The arithmetic core's `eval_agree_of_noOverflow` directly gives the
non-overflow scoped equivalence: on the non-overflow domain, checked
and SQLite modes produce identical `EvalResult`s. -/
theorem scoped_equivalence_non_overflow (ops : RealOps) (env : FunEnv)
    (expr : Expr)
    (h : expr.noOverflow ops env) :
    expr.evalChecked ops env = expr.evalSqlite ops env :=
  eval_agree_of_noOverflow ops env expr h

-- ============================================================
-- § 3. Overflow breaks completeness
-- ============================================================

/-- The canonical overflow witness: `maxValue + 1`.
Checked mode returns `.error .overflow`; SQLite mode returns `.value (.real _)`. -/
def overflowExpr : Expr :=
  .binop .add (.lit (.integer Int64.maxValue)) (.lit (.integer 1))

/-- `AllArithCompleteness` fails: the checked evaluator rejects the overflow
input where the SQLite evaluator has a valid real answer. This is conditional
on the concrete evaluation facts, which are verified by `#eval`/`#guard` in
the arithmetic core's Examples module. -/
theorem allArithCompleteness_fails_of (ops : RealOps) (env : FunEnv)
    (h1 : overflowExpr.evalChecked ops env = .error .overflow)
    (h2 : ∃ r, overflowExpr.evalSqlite ops env = .value (.real r)) :
    ¬ AllArithCompleteness ops env := by
  intro h
  obtain ⟨v, hchecked, _⟩ := h overflowExpr
  rw [h1] at hchecked
  exact absurd hchecked (by intro habs; exact EvalResult.noConfusion habs)

-- ============================================================
-- § 4. Source-of-failure classification
-- ============================================================

/-- Classify the source of an arithmetic error: either overflow
(a conformance gap from missing real promotion), a type error
(non-numeric operand), division by zero (both evaluators agree
on the error), or unknown function. -/
inductive FailureSource where
  | overflow
  | typeError
  | divisionByZero
  | unknownFunction (name : String) (arity : Nat)
  deriving DecidableEq

/-- Classify an arithmetic error into its failure source. -/
def classifyFailure : ArithError → FailureSource
  | .overflow => .overflow
  | .typeError => .typeError
  | .divisionByZero => .divisionByZero
  | .unknownFunction name arity => .unknownFunction name arity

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

-- ============================================================
-- § 5. Domain relationships
-- ============================================================

/-- The non-overflow domain is a subset of the full domain. -/
theorem non_overflow_subset_all (ops : RealOps) (env : FunEnv)
    (u : Unit) (expr : Expr) :
    NonOverflowDomain ops env u expr → AllArithDomain u expr :=
  fun _ => trivial

/-- If the non-overflow predicate holds and checked mode produces a value,
then SQLite mode produces the same value (immediate from agreement). -/
theorem checked_value_eq_sqlite_of_noOverflow (ops : RealOps) (env : FunEnv)
    (expr : Expr) (v : NumericValue)
    (hno : expr.noOverflow ops env)
    (hchecked : expr.evalChecked ops env = .value v) :
    expr.evalSqlite ops env = .value v := by
  rw [← scoped_equivalence_non_overflow ops env expr hno]
  exact hchecked

/-- If the non-overflow predicate holds and checked mode produces an error,
then SQLite mode produces the same error (immediate from agreement). -/
theorem checked_error_eq_sqlite_of_noOverflow (ops : RealOps) (env : FunEnv)
    (expr : Expr) (e : ArithError)
    (hno : expr.noOverflow ops env)
    (hchecked : expr.evalChecked ops env = .error e) :
    expr.evalSqlite ops env = .error e := by
  rw [← scoped_equivalence_non_overflow ops env expr hno]
  exact hchecked

end Silmaril.SQLite.Relational.Conformance
