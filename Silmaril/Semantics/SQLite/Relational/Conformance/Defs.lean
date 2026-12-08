module

public import Silmaril.Semantics.SQLite.Relational.Arithmetic.Defs
public import Silmaril.Semantics.Relational.UB.QueryDefs

/-!
# Conformance predicates for SQLite semantics

Generic directional soundness and completeness predicates for comparing
a **checked semantics** (a verification tool's model) against a
**reference semantics** (what sqlite3 actually does). Both may be
deterministic or nondeterministic.

The arithmetic-specific predicates are parameterized over the evaluator
types from `Silmaril.SQLite.Relational.Arithmetic.Defs` — the sibling
arithmetic core provides `Expr.evalChecked` / `Expr.evalSqlite` and
`Expr.noOverflow`. This module shapes conformance around those types
rather than duplicating numeric operations.

## Key distinctions

- **Soundness** means: every result the checked semantics reports is also a
  result of the reference semantics. A sound checked tool never claims
  something the real database cannot produce.

- **Completeness** means: every result of the reference semantics is also
  reported by the checked semantics. A complete checked tool misses nothing
  the real database can produce.

- **Non-overflow domain:** `NonOverflowDomain` restricts to expressions
  satisfying `Expr.noOverflow`. On that domain, `eval_agree_of_noOverflow`
  (from the arithmetic core's Thms) gives exact equality.

- **Full domain:** `AllArithSoundness` / `AllArithCompleteness` apply over
  *all* arithmetic expressions. Soundness holds (the checker rejects
  overflow, so it never claims a wrong result) but completeness fails
  (the checker misses the real values sqlite3 produces via promotion).

- **Errors as observations:** Defined errors (division by zero) are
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

/-- An expression where no intermediate integer computation overflows.
This is exactly `Expr.noOverflow` from the arithmetic core—the domain
where checked mode and SQLite mode agree (by `eval_agree_of_noOverflow`). -/
def NonOverflowDomain (ops : RealOps) (env : FunEnv) :
    Domain Unit Expr :=
  fun _ expr => expr.noOverflow ops env

/-- All expressions (the full arithmetic domain). -/
def AllArithDomain : Domain Unit Expr :=
  fun _ _ => True

/-- Expressions where the checked evaluator rejects specifically due to
overflow. These are the expressions in the conformance gap: checked mode
says "overflow", SQLite mode produces a real-valued result. -/
def OverflowDomain (ops : RealOps) (env : FunEnv) :
    Domain Unit Expr :=
  fun _ expr => expr.evalChecked ops env = .error .overflow

-- ============================================================
-- § 4. Arithmetic conformance predicates
-- ============================================================

/-- Soundness on the non-overflow domain: when the non-overflow predicate
holds, the checked and SQLite evaluators produce the same `EvalResult`.
This is the core content of `eval_agree_of_noOverflow`. -/
def NonOverflowAgreement (ops : RealOps) (env : FunEnv) : Prop :=
  DetSoundness (Result := EvalResult)
    (NonOverflowDomain ops env)
    (fun _ expr => expr.evalChecked ops env)
    (fun _ expr => expr.evalSqlite ops env)

/-- Soundness on the full domain: when the checked evaluator accepts an
input (produces a value, not an error), the SQLite evaluator agrees.
This is a weaker form that follows from mode agreement restricted to
the value case. -/
def AllArithSoundness (ops : RealOps) (env : FunEnv) : Prop :=
  ∀ (expr : Expr) (v : NumericValue),
    expr.evalChecked ops env = .value v → expr.evalSqlite ops env = .value v

/-- Completeness on the full domain: for every expression, the checked
evaluator produces a value that agrees with the SQLite evaluator.
This fails because the checked evaluator rejects overflow inputs where
SQLite mode succeeds. -/
def AllArithCompleteness (ops : RealOps) (env : FunEnv) : Prop :=
  ∀ (expr : Expr),
    ∃ v, expr.evalChecked ops env = .value v ∧
         expr.evalSqlite ops env = .value v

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
