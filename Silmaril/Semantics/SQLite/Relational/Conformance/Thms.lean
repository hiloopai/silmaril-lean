module

public import Silmaril.Semantics.SQLite.Relational.Conformance.Defs

/-!
# Generic conformance implications

Structural relationships between the conformance predicates defined in
`Conformance.Defs`. These are purely generic: they depend only on the
predicate structure, not on any evaluation semantics.

## Key results

- `agreement_implies_soundness`: Agreement subsumes soundness.
- `agreement_implies_completeness`: Agreement subsumes completeness.
- `det_soundness_to_relational`: Deterministic soundness lifts to the
  relational (nondeterministic) predicate.
- `domain_restrict_soundness`: Soundness on a larger domain implies
  soundness on any subdomain.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Conformance

-- ============================================================
-- § 1. Agreement decomposition
-- ============================================================

/-- Soundness follows from agreement. -/
theorem agreement_implies_soundness {DB Query Result : Type*}
    {domain : Domain DB Query} {impl spec : QueryRel DB Query Result}
    (h : Agreement domain impl spec) : Soundness domain impl spec :=
  h.soundness

/-- Completeness follows from agreement. -/
theorem agreement_implies_completeness {DB Query Result : Type*}
    {domain : Domain DB Query} {impl spec : QueryRel DB Query Result}
    (h : Agreement domain impl spec) : Completeness domain impl spec :=
  h.completeness

-- ============================================================
-- § 2. Deterministic lifting
-- ============================================================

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
-- § 3. Domain restriction
-- ============================================================

/-- Soundness on a larger domain implies soundness on any subdomain,
provided the subdomain is nonempty and reachable. -/
theorem domain_restrict_soundness {DB Query Result : Type*}
    {large small : Domain DB Query}
    {impl spec : QueryRel DB Query Result}
    (h : Soundness large impl spec)
    (sub : ∀ db query, small db query → large db query)
    (reach : ∃ db query result, small db query ∧ impl db query result) :
    Soundness small impl spec where
  reachable := reach
  sound db query result hdom himpl := h.sound db query result (sub db query hdom) himpl

/-- Completeness on a larger domain implies completeness on any subdomain,
provided the subdomain is nonempty and reachable in the specification. -/
theorem domain_restrict_completeness {DB Query Result : Type*}
    {large small : Domain DB Query}
    {impl spec : QueryRel DB Query Result}
    (h : Completeness large impl spec)
    (sub : ∀ db query, small db query → large db query)
    (reach : ∃ db query result, small db query ∧ spec db query result) :
    Completeness small impl spec where
  reachable := reach
  complete db query result hdom hspec := h.complete db query result (sub db query hdom) hspec

end Silmaril.SQLite.Relational.Conformance
