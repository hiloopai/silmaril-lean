# Sound verification reductions

Import `Silmaril.Logic.Reduction.Thms` and use
`Silmaril.Logic.SoundReduction sourceValid backendValid`. Each predicate keeps
the semantics of its own problem type. A source predicate can be validity in a
chosen interpretation or a room's entailment judgment. A backend predicate can
be SMT unsatisfiability, `SAT.CNF.Unsat`, or arithmetic infeasibility.
[Definitions](../../Silmaril/Logic/Reduction/Defs.lean) ·
[Theorems](../../Silmaril/Logic/Reduction/Thms.lean)

A reduction provides `obligations : Source → Set Backend` and proves
`(∀ q ∈ obligations p, backendValid q) → sourceValid p` for each `p`. An
empty set therefore requires a proof of source validity without backend input.
If a producer can reject a source, instantiate the reduction on the admitted
fragment (for example, a subtype carrying evidence of successful encoding).

## Enumeration, composition and certificates

- `ofIndexed` uses the range of a family whose index type can depend on the
  source. For an existing set, `all_valid_iff_indexed` requires equality with
  the range. An image of a subset is the range of the map on that subtype.
  Equivalently, Mathlib's `Set.forall_mem_image` quantifies over just the
  permitted indices.
- `ofList` uses membership in the emitted list. For an existing set,
  `all_valid_iff_list` requires membership to agree in both directions.
  Repeated entries are fine. A list can present a set only when it enumerates
  every element and contains only elements of that set.
- `first.comp second` generates the final problems reachable through a
  generated intermediate problem. `all_valid_comp_iff` identifies this
  flattened validity condition with the nested condition. A final problem
  reached along multiple paths needs just one proof.
- `reduction.certify` uses a checker soundness theorem
  `accepts q c → backendValid q` and a witness
  `∀ q ∈ reduction.obligations p, ∃ c, accepts q c`. The certificate type may
  depend on `q`. For a Boolean checker use `accepts q c := check q c = true`.
  Acceptance is always for the generated problem itself.

The TLA+ SMT bridge fixes the interpretation and uses `Obligation.Valid`
for the source. For admitted inputs, it emits one assertion list with
backend validity `Refutation.Unsat Resolution.Holds`. Alethe proves that
judgment via checked replay and `certify` transports it to source validity.
A backend using the packaged UFLIA sentence can use `Sentence.Unsat` with
its own reduction and checker soundness theorems.
[TLA+ Alethe client](tla-alethe.md) ·
[Packaged UFLIA semantics](../../Silmaril/Logic/Smt/Uflia/Packaged/Defs.lean)

## SAT, arithmetic and theory erasure

When both predicates mean UNSAT, a sufficient proof for bitblasting is that
each satisfying source valuation yields a satisfying assignment for some
generated CNF. If every CNF has a checked LRAT refutation, any such source
valuation gives a contradiction. The compiled example proves a DIMACS CNF
unsatisfiable by checking two distinct LRAT refutations, one for each value of
variable 2. Its input and checker come from the existing SAT library.
[SAT example](../../Silmaril/Logic/Reduction/Examples.lean) ·
[LRAT checker](../../Silmaril/Logic/SAT/LRAT/Thms.lean)

A mixed bundle can use a sum of CNFs and arithmetic systems as the backend
type, with validity and certificate checking defined by cases. The reduction
proof must justify how all the obligations establish the source judgment,
including any reasoning that connects the theories. The existing arithmetic
checker can discharge infeasibility of supported systems.
[Arithmetic checker](../../Silmaril/Logic/LinArith/Thms.lean)

Theory erasure can treat theory atoms as Boolean variables. Show that every
source countermodel gives an assignment satisfying an abstract counterexample
query. Then an UNSAT certificate for that query rules out the countermodel.
An abstract SAT assignment can violate the erased theory. For example, an
assignment can set both `x < 0` and `0 ≤ x` to true if they are represented as
independent Boolean atoms.

## Stronger properties

**Completeness of a reduction** is the converse implication from source
validity to validity of all generated obligations. For UNSAT predicates,
soundness plus this converse gives **equisatisfiability** classically. A source
counterexample exists exactly when at least one generated problem is
satisfiable. For one generated problem this is the usual SAT equivalence.
**Checker completeness** would additionally assert that each semantically
valid backend problem has an accepted certificate.

**Countermodel reconstruction** is a witness-level result. It takes a
satisfying model of a generated problem and constructs a source countermodel
with a proof that it satisfies the source premises and falsifies the goal.
Existential SAT equivalence supplies existence. Translating a supplied
assignment needs its own theorem. For an abstraction that admits spurious
assignments, reconstruction requires a condition certifying that the
assignment is realizable in the source theory.

```sh
lake build --wfail +Silmaril.Logic.Reduction.Examples
```
