module

public import Silmaril.Semantics.SQLite.Relational.Arithmetic.Thms

/-!
# Conformance implications and scoped equivalence

This module proves the relationships between the conformance predicates
defined in `Conformance.Defs` for the arithmetic evaluation layer.

## Key results

- `agreement_implies_soundness`: Agreement subsumes soundness.
- `agreement_implies_completeness`: Agreement subsumes completeness.
- `det_soundness_to_relational`: Deterministic soundness lifts to the
  relational (nondeterministic) predicate.
- `non_overflow_domain_restricts_all`: The non-overflow domain is a
  restriction of the full domain.
- `non_overflow_soundness_of_all`: Full-domain soundness implies
  non-overflow soundness (domain restriction).
- `overflow_breaks_scoped_equivalence`: Explicit witness that the scoped
  equivalence between checked and reference semantics does *not* extend
  to the overflow domain.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Conformance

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
-- § 2. Domain restriction
-- ============================================================

/-- The non-overflow domain is a subset of the full domain. -/
theorem non_overflow_subset_all {Col : Type} (env : Col → SqlValue) (expr : Arithmetic.ArithExpr Col) :
    Arithmetic.Conformance.NonOverflowDomain env expr → Arithmetic.Conformance.AllArithDomain env expr :=
  fun _ => trivial

/-- Full-domain soundness restricts to non-overflow soundness. -/
theorem non_overflow_soundness_of_all_soundness {Col : Type}
    (h : Arithmetic.Conformance.AllArithSoundness Col) :
    ∀ (env : Col → SqlValue) (expr : Arithmetic.ArithExpr Col) (v : SqlValue),
      Arithmetic.checkedEval env expr = .ok v → Arithmetic.arithEval env expr = v :=
  fun env expr v hok => h env expr v hok

-- ============================================================
-- § 3. Scoped equivalence and its failure
-- ============================================================

open Arithmetic in
/-- On the non-overflow domain, the checked evaluator's successful results
agree with the reference evaluator. This is a *scoped* equivalence—it holds
only where the checked evaluator does not reject. -/
theorem scoped_equivalence_non_overflow {Col : Type}
    (env : Col → SqlValue) (expr : ArithExpr Col) (v : SqlValue)
    (hok : checkedEval env expr = .ok v) :
    arithEval env expr = v := by
  exact checkedEval_ok_implies_arithEval env expr v hok

open Arithmetic in
/-- The scoped equivalence does NOT extend to the overflow domain: at the
overflow boundary, the checked evaluator rejects while the reference
evaluator produces a valid (real) result. This is a concrete
non-implication / counterexample. -/
theorem overflow_breaks_equivalence :
    ∃ (env : Fin 0 → SqlValue) (expr : ArithExpr.Const),
      checkedEval env expr = .error .overflow ∧
      (arithEval env expr).storageClass = .real := by
  exact ⟨Fin.elim0, maxIntPlusOne,
    checkedEval_maxIntPlusOne_overflow,
    arithEval_maxIntPlusOne_is_real⟩

-- ============================================================
-- § 4. Source-of-failure classification
-- ============================================================

open Arithmetic in
/-- Classify the source of a checked evaluation failure: either overflow
(a conformance gap from missing real promotion) or a syntactic limitation
(non-integer operand). Division/modulo by zero is a third distinct case
where both evaluators agree (reference → NULL, checked → error). -/
inductive FailureSource where
  | overflow
  | syntactic
  | divisionByZero
  | moduloByZero

open Arithmetic in
/-- Classify a checked evaluation error. -/
def classifyFailure : CheckedArithError → FailureSource
  | .overflow => .overflow
  | .nonIntegerOperand => .syntactic
  | .divisionByZero => .divisionByZero
  | .moduloByZero => .moduloByZero

open Arithmetic in
/-- An overflow failure is *not* a syntactic limitation. -/
theorem overflow_not_syntactic :
    classifyFailure .overflow ≠ .syntactic := by
  intro h; exact FailureSource.noConfusion h

/-- A syntactic failure is *not* an overflow gap. -/
open Arithmetic in
theorem syntactic_not_overflow :
    classifyFailure .nonIntegerOperand ≠ .overflow := by
  intro h; exact FailureSource.noConfusion h

end Silmaril.SQLite.Relational.Conformance
