module

public import Silmaril.Semantics.Relational.Query.Defs
public import Silmaril.Semantics.Relational.UB.QueryDefs

/-!
# Conformance predicates for relational semantics

Generic directional soundness and completeness predicates for comparing
an **implementation semantics** (a verification tool's model) against a
**specification semantics** (what the real system does). Both may be
deterministic or nondeterministic.

These predicates are entirely generic: they are parameterized by
`DB`, `Query`, `Result` and a `Domain` predicate. They specialize to any
relational query semantics—SQL arithmetic, statement execution, write
operations, etc.—by choosing the type parameters and domain.

## Key distinctions

- **Soundness** means: every result the implementation reports at an
  admitted input is also a result of the specification. A sound
  implementation never claims something the real system cannot produce.

- **Completeness** means: every result of the specification at an
  admitted input is also reported by the implementation. A complete
  implementation misses nothing the real system can produce.

- **Domain predicates** select which (db, query) pairs are admitted.
  Restricting the domain weakens the obligation: soundness on a subset
  is easier to prove than soundness on the full domain.

- **Errors as observations:** Defined errors (e.g. division by zero)
  are ordinary observations in both models. UB is separate and handled
  by `ExplicitSoundness` / `ExplicitCompleteness`.

- **Post-state for writes:** `WriteSoundness` compares post-state via
  `StatefulQueryRel`. The observation-level variant `ObservationalSoundness`
  applies a view function to compare projected results.

- **No vacuous proofs:** Soundness and completeness are stated with
  explicit reachability: a conformance proof must witness at least one
  admitted input.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Conformance

open Silmaril.Relational (QueryRel StatefulQueryRel)
open Silmaril.Relational.UB (ExplicitQuery)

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
-- § 3. Observation-level conformance (for ND / write cases)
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
    (impl spec : StatefulQueryRel DB Query Result) : Prop :=
  Soundness domain impl.toQueryRel spec.toQueryRel

-- ============================================================
-- § 4. UB-aware conformance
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
