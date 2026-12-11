# ATP and SMT refutation conventions

[ATP.Problem](../../../Silmaril/Logic/ATP/Defs.lean) pairs an institutional
presentation with finite local assumptions and a goal. For a satisfiability
query, a refutation establishes inconsistency of the background and local
assumptions. For a theorem query, it establishes entailment from those same
assumptions. The refutation form adds the chosen negation of the theorem goal.
An existing `LogicalSystem` can establish the same entailment via
[`valid_of_derivesOver`](../../../Silmaril/Logic/ATP/Thms.lean).

To turn unsatisfiability of the refutation form into theorem validity,
`valid_of_refutation` needs every model falsifying the goal to satisfy its
chosen negation. The converse in `valid_iff_refutation` also needs every
model satisfying that negation to falsify the goal. The
[QF-UFLIA specialization](../../../Silmaril/Logic/Smt/Convention/Thms.lean)
proves both directions for its built-in negation. Standard integer and Boolean
operations, typed equality and uninterpreted functions come from the existing
QF-UFLIA room. Its presentation can supply further background axioms.

A clausal backend may emit finite lists of clauses over the existing
`Signed` atoms. `clausalReduction` requires each model of the source
refutation form to satisfy the emitted clauses under its atom interpretation.
The [LRAT adapter](../../../Silmaril/Logic/ATP/LRAT/Thms.lean) additionally
requires the DIMACS numbering to be nonzero and injective on the emitted
support. Its [example](../../../Silmaril/Logic/ATP/LRAT/Examples.lean) composes
those reductions and checks an LRAT proof against the resulting CNF.

The [Alethe adapter](../../../Silmaril/ProofFormats/Alethe/Convention/Thms.lean)
takes a supplied encoding of the same SMT refutation form. Every theory model
of that form must induce a propositional valuation satisfying the emitted
assertions. The existing Alethe checker replays its propositional rules
against exactly those assertions. Arithmetic comparisons and equality may be
represented as atoms. The checker covers the existing propositional Alethe
fragment and gives no theory-lemma replay or general SMT-LIB translation.
The [example](../../../Silmaril/ProofFormats/Alethe/Convention/Examples.lean)
proves the encoding condition for an integer bound, checks the indexed proof
in the kernel, and exercises acceptance and rejection of the textual proof.

These adapters use `SoundChecker` for accepted evidence, `SoundReduction` for
composing backend obligations, and `Room.checkUnsat` for a
`Room.CertifiedResult` indexed by the actual refutation sentences. A failed
check supplies no conclusion. The model-preservation conditions support sound
refutation transfer. A claim of equisatisfiability would also need a way to
recover source models from backend models.

## Primitives for a superposition backend

- Use [signed literals](../../../Silmaril/Logic/Consequence/Signed/Defs.lean) and
  [clause satisfaction](../../../Silmaril/Logic/Consequence/Gentzen/Clausal/Defs.lean)
  with an atom interpretation. For clauses with free variables, interpret the
  atoms at a model and assignment, then universally close the whole clause
  over assignments.
- Use the existing [many-sorted first-order syntax](../../../Silmaril/Logic/Institution/Examples/FirstOrder.lean)
  for typed terms, predicate atoms and equality. A backend can choose an atom
  type built from its term contexts and interpret it in the first-order room.
- Use [indexed derivation lines](../../../Silmaril/Logic/Consequence/Derivation/Defs.lean)
  with backend-specific rule labels, premise references and a local soundness
  proof. Term ordering, literal selection, substitution, and the side conditions
  of individual inferences belong to that backend.

From the project root on the pinned toolchain:

```sh
lake build --wfail +Silmaril.Logic.ATP.LRAT.Examples +Silmaril.ProofFormats.Alethe.Convention.Examples
make check CHECK_TARGETS='+Silmaril.Logic.ATP.LRAT.Examples +Silmaril.ProofFormats.Alethe.Convention.Examples'
```
