# Checked propositional tableaux

`Silmaril.Logic.Tableau.Propositional.Defs` defines signed formulas over the
classical propositional institution's `PL.Formula` and branches with a list of
pending assertions and a list of SAT `Literal`s. `Branch.next` processes the
head of the pending list. It closes on true falsity, moves atoms to the literal
list, and gives one or two children for the connective rules. Once the pending
list is empty, closure requires a complementary pair of literals.

`Certificate.check` replays a caller-supplied tree against a caller-supplied
branch. A leaf claims closure, a unary node supplies one child, and a split
supplies both children in rule order. `Propositional.Thms` proves that each step
preserves the satisfying valuations (`Branch.next_iff`) and that every accepted
certificate refutes its branch (`Certificate.check_sound`).

`Branch.ofEntailment Γ φ` asserts the finite premises `Γ` true and the
conclusion `φ` false. `Certificate.check_entails` turns acceptance into
`(PL.room P).Entails {ψ | ψ ∈ Γ} φ`. The empty premise list checks validity by
refuting the false assertion of `φ` with `Certificate.check_valid`.

`Propositional.Search.Thms` includes `Branch.findCertificate`. Search decreases
the total number of nodes in pending formulas at each recursive call. For atoms
with decidable equality, a result of `some c` provides a certificate accepted by
the checker, and `none` implies that an existing propositional valuation
satisfies the branch. The resulting equivalence with institution entailment is
`Branch.exists_entailment_certificate_iff`.

A first-order instantiation rule would need a capture-avoiding substitution
lemma relating term evaluation to formula satisfaction under an extended
assignment. True universals and false existentials may stay on the branch for
later instances. True existentials and false universals can introduce a fresh
eigenconstant, with a proof that a model can interpret it as a witness and reduce
along the signature extension. Replay would verify term sorts and freshness.
The repository's many-sorted institution allows empty carriers, so instantiation
must account for whether a given sort has a term or witness.
[First-order institution](../../../Silmaril/Logic/Institution/Examples/FirstOrder.lean)

The termination measure and completeness theorem here cover propositional tableaux.

```sh
lake build --wfail +Silmaril.Logic.Tableau.Propositional.Tests
lake build --wfail +Silmaril.Logic.Tableau.Propositional.Search.Tests
```
