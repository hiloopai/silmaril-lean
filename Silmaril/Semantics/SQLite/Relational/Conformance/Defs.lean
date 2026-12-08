module

public import Silmaril.Semantics.SQLite.Relational.Arithmetic.Defs
public import Silmaril.Semantics.Relational.UB.QueryDefs

/-!
# Conformance predicates for SQLite semantics

Generic directional soundness and completeness predicates for comparing
a **checked semantics** (a verification tool's model) against a
**reference semantics** (what sqlite3 actually does). Both may be
deterministic or nondeterministic.

## Key distinctions

- **Soundness** means: every result the checked semantics reports is also a
  result of the reference semantics. A sound checked tool never claims
  something the real database cannot produce.

- **Completeness** means: every result of the reference semantics is also
  reported by the checked semantics. A complete checked tool misses nothing
  the real database can produce.

- **Overflow domain:** `NonOverflowSoundness` / `NonOverflowCompleteness`
  restrict to inputs that *do not trigger* integer overflow. On that domain
  both should hold for a correct integer-only checker.

- **Full domain:** `AllArithSoundness` / `AllArithCompleteness` apply over
  *all* arithmetic inputs including overflow. Here soundness may hold
  (the checker rejects overflow, so it never claims a wrong result) but
  completeness fails (the checker misses the real values sqlite3 produces).

- **Syntactic unsupportedness vs absence of overflow:** `CheckedArithError`
  distinguishes `.overflow` from `.nonIntegerOperand`. Both are rejections but
  with different conformance implications.

- **Errors as observations:** Defined errors (division by zero → NULL) are
  ordinary observations in both models. UB (`UBReason.bindFinalized`) is
  separate.

- **Post-state for writes:** Conformance over write statements would compare
  `Connection` post-state. This module's predicates are parametric in the
  observation type to support both read and write positions.

- **No vacuous proofs:** Soundness and completeness are stated with explicit
  reachability: a conformance proof must witness at least one admitted input.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Conformance

open Silmaril.Relational (QueryRel)
open Silmaril.Relational.UB (ExplicitQuery CatastrophicQuery)
open Silmaril.SQLite.Relational.Arithmetic

-- ============================================================
-- § 1. Generic directional predicates
-- ============================================================

universe u v

/-- A domain predicate selecting which (db, query) pairs are admitted. -/
abbrev Domain (DB Query : Type*) := DB → Query → Prop

/-- Soundness over a domain: every result the implementation reports at an
admitted input is also a result of the specification. -/
structure Soundness {DB Query Result : Type*}
    (domain : Domain DB Query)
    (impl spec : QueryRel DB Query Result) : Prop where
  /-- At least one input is admitted and has a result. -/
  reachable : ∃ db query result, domain db query ∧ impl db query result
  /-- Every implementation result at an admitted input is specification-conforming. -/
  sound : ∀ db query result, domain db query → impl db query result → spec db query result

/-- Completeness over a domain: every result the specification reports at an
admitted input is also a result of the implementation. -/
structure Completeness {DB Query Result : Type*}
    (domain : Domain DB Query)
    (impl spec : QueryRel DB Query Result) : Prop where
  /-- At least one input is admitted and has a specification result. -/
  reachable : ∃ db query result, domain db query ∧ spec db query result
  /-- Every specification result at an admitted input is implementation-conforming. -/
  complete : ∀ db query result, domain db query → spec db query result → impl db query result

/-- Exact agreement over a domain: soundness and completeness together. -/
structure Agreement {DB Query Result : Type*}
    (domain : Domain DB Query)
    (impl spec : QueryRel DB Query Result) : Prop where
  soundness : Soundness domain impl spec
  completeness : Completeness domain impl spec

-- ============================================================
-- § 2. Deterministic specializations
-- ============================================================

/-- For deterministic evaluators, soundness reduces to result equality at
admitted inputs. -/
structure DetSoundness {DB Query Result : Type*} [DecidableEq Result]
    (domain : Domain DB Query)
    (impl spec : DB → Query → Result) : Prop where
  reachable : ∃ db query, domain db query
  sound : ∀ db query, domain db query → impl db query = spec db query

/-- For deterministic evaluators, agreement is simply equality at all
admitted inputs. -/
abbrev DetAgreement {DB Query Result : Type*} [DecidableEq Result]
    (domain : Domain DB Query)
    (impl spec : DB → Query → Result) :=
  DetSoundness domain impl spec

-- ============================================================
-- § 3. Domains for arithmetic conformance
-- ============================================================

/-- An environment and expression where the checked evaluator succeeds
(no overflow, no non-integer operand). -/
def NonOverflowDomain {Col : Type} :
    Domain (Col → SqlValue) (ArithExpr Col) :=
  fun env expr => ∃ v, checkedEval env expr = .ok v

/-- All environments and expressions (the full arithmetic domain). -/
def AllArithDomain {Col : Type} :
    Domain (Col → SqlValue) (ArithExpr Col) :=
  fun _ _ => True

/-- Environments and expressions where the checked evaluator rejects
specifically due to overflow (not due to non-integer operands). -/
def OverflowDomain {Col : Type} :
    Domain (Col → SqlValue) (ArithExpr Col) :=
  fun env expr => checkedEval env expr = .error .overflow

-- ============================================================
-- § 4. Arithmetic conformance predicates
-- ============================================================

/-- Soundness on the non-overflow domain: when the checked evaluator accepts
an input, its result equals the reference evaluator's result. -/
def NonOverflowSoundness (Col : Type) : Prop :=
  DetSoundness (Result := SqlValue)
    (NonOverflowDomain (Col := Col))
    (fun env expr => match checkedEval env expr with
      | .ok v => v
      | .error _ => .null)
    (fun env expr => arithEval env expr)

/-- Completeness on the non-overflow domain: every reference result at a
non-overflowing input is also the checked result. This is the same as
soundness for deterministic evaluators—both directions give equality. -/
def NonOverflowCompleteness (Col : Type) : Prop :=
  DetSoundness (Result := SqlValue)
    (NonOverflowDomain (Col := Col))
    (fun env expr => arithEval env expr)
    (fun env expr => match checkedEval env expr with
      | .ok v => v
      | .error _ => .null)

/-- Soundness on the full domain: when the checked evaluator accepts an
input, its result equals the reference evaluator's result. When it
rejects, the rejection does not claim a wrong answer. This version uses
the error-carrying result type. -/
def AllArithSoundness (Col : Type) : Prop :=
  ∀ (env : Col → SqlValue) (expr : ArithExpr Col) (v : SqlValue),
    checkedEval env expr = .ok v → arithEval env expr = v

/-- Completeness on the full domain fails in the presence of overflow:
the checked evaluator rejects inputs where the reference evaluator
produces a valid real. This is the *expected* failure mode. -/
def AllArithCompleteness (Col : Type) : Prop :=
  ∀ (env : Col → SqlValue) (expr : ArithExpr Col),
    ∃ v, checkedEval env expr = .ok v ∧ arithEval env expr = v

-- ============================================================
-- § 5. Observation-level conformance (for ND / write cases)
-- ============================================================

/-- An observation type tags the output with its source: the query result
and optionally the final database state. -/
structure Observation (Result DB : Type*) where
  result : Result
  finalDB : Option DB := none

/-- Soundness with observation function: implementation observations
are a subset of specification observations. -/
def ObservationalSoundness {DB Query Result Obs : Type*}
    (domain : Domain DB Query)
    (observe : Result → Obs)
    (impl spec : QueryRel DB Query Result) : Prop :=
  Soundness domain (impl.observe observe) (spec.observe observe)

/-- Write-position conformance: the implementation's post-state at an
admitted input agrees with the specification's post-state. -/
def WriteSoundness {DB Query Result : Type*}
    (domain : Domain DB Query)
    (impl spec : Silmaril.Relational.StatefulQueryRel DB Query Result) : Prop :=
  Soundness domain impl.toQueryRel spec.toQueryRel

-- ============================================================
-- § 6. UB-aware conformance
-- ============================================================

/-- Soundness in the presence of explicit UB: at non-UB inputs, the
implementation is sound against the specification. At UB inputs, the
implementation may do anything. -/
structure ExplicitSoundness {DB Query Result Reason : Type*}
    (impl : ExplicitQuery DB Query Result Reason)
    (spec : ExplicitQuery DB Query Result Reason) : Prop where
  /-- At least one input is defined in the implementation. -/
  reachable : ∃ db query, (impl db query).Safe
  /-- At every safe (non-UB) implementation input, results are specification-conforming. -/
  sound : ∀ db query, (impl db query).Safe → (impl db query).results ⊆ (spec db query).results

/-- Completeness in the presence of explicit UB: at every defined
specification input, the implementation also defines a conforming result. -/
structure ExplicitCompleteness {DB Query Result Reason : Type*}
    (impl : ExplicitQuery DB Query Result Reason)
    (spec : ExplicitQuery DB Query Result Reason) : Prop where
  reachable : ∃ db query, (spec db query).Safe
  complete : ∀ db query, (spec db query).Safe → (spec db query).results ⊆ (impl db query).results

end Silmaril.SQLite.Relational.Conformance
