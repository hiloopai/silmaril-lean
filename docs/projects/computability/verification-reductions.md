# Sound verification reductions

Import `Silmaril.Logic.Reduction.Thms` and use
`Silmaril.Logic.SoundReduction sourceValid backendValid`. Each predicate keeps
the semantics of its own problem type. A source predicate can be validity in a
chosen interpretation or a room's entailment judgment. A backend predicate can
be SMT unsatisfiability, `SAT.CNF.Unsat`, or arithmetic infeasibility.
[Definitions](../../../Silmaril/Logic/Reduction/Defs.lean) ·
[Theorems](../../../Silmaril/Logic/Reduction/Thms.lean)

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
[TLA+ Alethe client](../logic/tla-alethe.md) ·
[Packaged UFLIA semantics](../../../Silmaril/Logic/Smt/Uflia/Packaged/Defs.lean)

## SAT, arithmetic and theory erasure

When both predicates mean UNSAT, a sufficient proof for bitblasting is that
each satisfying source valuation yields a satisfying assignment for some
generated CNF. If every CNF has a checked LRAT refutation, any such source
valuation gives a contradiction. The compiled example proves a DIMACS CNF
unsatisfiable by checking two distinct LRAT refutations, one for each value of
variable 2. Its input and checker come from the existing SAT library.
[SAT example](../../../Silmaril/Logic/Reduction/Examples.lean) ·
[LRAT checker](../../../Silmaril/Logic/SAT/LRAT/Thms.lean)

`DPLLT.Mixed` implements such a mixed bundle for typed ground UFLIA. A source carries a
Boolean skeleton over a typed atom table and the clauses proposed to strengthen it.
Its obligations have type `Lemma A ⊕ SAT.CNF`: one lemma per proposed clause, which is
valid when the clause holds in every UFLIA model (`ValidClause`), and the exact skeleton CNF
with every proposed clause appended, which is valid when it is unsatisfiable. A clause
strengthens the skeleton only as an obligation. `SoundChecker.sum` checks each side with its
own checker and certificate type. `Mixed.checker theory` pairs any lemma checker with the
existing LRAT checker. The reduction's soundness is the existing
`unsat_of_learned_unsat`.
[Mixed obligations](../../../Silmaril/Logic/Smt/DPLLT/Mixed/Thms.lean)

There are three front ends. `Clausal` takes clauses over the atom table and reads them back
as the UFLIA problem `recompose atoms clauses`. Its CNF is `DPLLT.abstract`, which the kernel
evaluates. `Source` takes a nonclausal problem and clausifies it with
`Clausification.skeleton`. The kernel cannot evaluate that CNF: Std's AIG cache hashes nodes
with the opaque `mixHash`, so evaluation gets stuck before the graph size is known. Checks
on this path are Boolean hypotheses that compiled code evaluates with `#guard`.

`Clausified` takes a nonclausal problem with an atom table and CNF proved `Faithful` to it:
every model of the problem extends to an assignment that realizes the table and satisfies the
CNF. That is the one property refutation needs (`Clausification.unsat_of_faithful`), and the
AIG skeleton has it too (`skeleton_faithful`). Its table and CNF come from
`Clausification.Direct.encode`, a plain Tseitin encoder over lists that is structurally
recursive in the typed source and has no hashing, so the kernel evaluates it. Theory atoms keep
the `AtomMap` numbering `i + 1` and gates are numbered above them, as in the skeleton. Atoms
are shared through an `AtomTest`. `AtomTest.structural` compares typed terms node by node with
`Uflia.Term.same`, given a test for the signature's own symbols. Alternatively, an untrusted
compiler supplies the table and CNF as a `Direct.Candidate`. The kernel accepts it only when
`Candidate.check` finds exactly the encoder's CNF and a table that the atom test matches entry
by entry. `Clausified.direct` and `Clausified.ofCandidate` build the source, and
`clausifiedReduction` is the `SoundReduction`.
[Direct clausification](../../../Silmaril/Logic/Smt/DPLLT/Clausification/Direct/Thms.lean) ·
[Structural comparison](../../../Silmaril/Logic/Smt/Uflia/Same/Thms.lean)

`DPLLT.Arith` is the linear integer lemma checker. It reads the negation of a clause as
signed comparisons `s ≤ t`, `s < t` and `s = t` over `Int`. These become `LinArith` rows,
with strict and negated comparisons tightened by one over the integers. An accepted
Farkas or integer split certificate (`LinArith.Integer`) proves the clause valid
(`checkClause_sound`). Literals, `+`, `-` and scaling are interpreted. A `LeafKey` names
other integer terms by variables, and it must be injective: equal names denote equal terms.
Boolean atoms, Boolean UF applications, comparisons at other sorts, negated equalities and
unnamed leaves are rejected. No atom is read as arithmetic unless it is a typed comparison.
[Arithmetic lemmas](../../../Silmaril/Logic/Smt/DPLLT/Arith/Thms.lean)

In the example, `(x < y ∨ flag) ∧ (y < x + 1 ∨ flag) ∧ ¬flag` has a satisfiable Boolean
erasure, so `erased_rejects` shows that no LRAT proof is accepted for it. The lemma
`¬(x < y) ∨ ¬(y < x + 1)` holds over the integers but not over the rationals. The kernel
checks its Farkas weights and an LRAT refutation of the strengthened CNF (`clausal_unsat`).
Altered weights, an altered sign, a weaker lemma and a lemma that uses `flag` are all
rejected. The nonclausal problem is refuted with no hypotheses (`problem_unsat`). The kernel
computes its table and CNF with the direct encoder and checks the same Farkas weights over
that table. It then checks an LRAT refutation of the exact strengthened CNF. In
`problem_unsat_of_candidate`, the clausal example's table and lemma are a compiler candidate,
which the kernel first matches to the encoder. The controls show that the unstrengthened direct
CNF is satisfiable (`direct_rejects`). Permuted, duplicated or truncated tables are rejected,
and so are a dropped, flipped or reordered clause. A changed source (`y < x + 2`, or no
`¬flag`) rejects the same candidate, and there the lemma has no certificate
(`changed_rejects`). Without an atom test, each `flag` is a separate variable and the hints
fail. The same lemma also closes the AIG skeleton under compiled checks
(`problem_unsat_of_checks`).
[Example](../../../Silmaril/Logic/Smt/DPLLT/Mixed/Example/Thms.lean)

Limits: the lemma certificates are supplied; nothing searches for them, and no solver is
called. The direct encoder does not share gates. Each atom lookup scans the table, and the
kernel evaluates by unfolding lists. It suits small and medium checked examples. The AIG
skeleton remains the efficient compiled path, and the kernel still cannot evaluate it. Only
soundness is proved for the direct encoder: a satisfying assignment of its CNF is not mapped back
to a model. Arithmetic and symbol tests are per signature (`LeafKey`, `SymbolTest`). The `TLA+` and `SE`
erasure path (`Resolution.Erasure`) has untyped atoms, which get no arithmetic reading.
A separate, opt-in typed encoding connects parsed integer TLA+ theorems instead; see below.

`TLA.Smt.Integer` encodes a constant-level TLA+ obligation lowered in the pinned integer
profile into this typed UFLIA fragment. Constants get a sort only from `c \in Int` (the pinned
`Integers` member) or `c \in BOOLEAN` hypotheses, and operators are admitted only by their pinned
declaration identities. `eval_int` and `eval_bool` prove that each admitted term keeps its
tagged value, so `valid_of_unsat` reads an unsatisfiable problem back as validity in every
policy. `mixedReduction` composes this with `clausifiedReduction` above, and
`Input.valid_of_lrat` closes it with the integer lemma checker and LRAT. The parsed theorem
`ASSUME NEW x \in Int, NEW y \in Int, NEW flag \in BOOLEAN, x < y \/ flag, y < x + 1 \/ flag
PROVE flag` is proved this way (`gap`). `TLA.Smt.Integer.Leaf` certifies a parsed `BY ONLY`
leaf instead: it selects the cited facts and `NEW` domains before typing, and binds the
certificates to that obligation (`Leaf.Certificate.valid_of_lrat`). The selection rules are `TLA.LeafScope`, which
`ProofFrontEnd` also uses. Under the opt-in integer lowering profile
(`TLA.Smt.Integer.Profile`), `ProofFrontEnd` itself resolves that leaf, and the kernel binds the
same kind of certificate to the leaf it returns. It also resolves a proof of labelled
assertion steps and unnamed `SUFFICES F` steps (`prepareProofWith`). `TLA.Smt.Integer.Steps`
certifies each leaf over its own scope, and its cut rules require every step's own proof and,
for `SUFFICES F`, the rest of the block's proof of `F`. Under an explicit leaf policy
(`LeafScope.LeafPolicy.sufficient`), a plain `BY` justification of `SUFFICES F` is read with
`F` among its usable facts, and its certificate is bound to exactly that selection
(`Steps.Proof.valid_of_scopedEvidence`). A named `<n>l. SUFFICES F` is the same cut
(`Steps.Statement.valid_of_namedSuffices`): `<n>l` cites `F` in the justification only, as
pinned tlapm reads it, and plain `BY` there is read under
`LeafScope.LeafPolicy.namedSufficient`. An unnamed `SUFFICES ASSUME H PROVE F` with one decided assumption
is read as a further cut (`Steps.Statement.valid_of_sufficesSequent`): its justification uses
the conditional `H => F`, built in Lean, and the rest of the block proves `F` with `H` as a
fact, under `LeafScope.LeafPolicy.sequent`. Both are instances of one list cut for
`SUFFICES ASSUME H₁, …, Hₖ PROVE F` (`Steps.Statement.valid_of_sequentCut`): the justification
uses the curried conditional `H₁ => … => Hₖ => F`, and the rest of the block proves `F` from
any facts that hold where all the assumptions do, each `Hᵢ` its own fact or their conjunction.
An unnamed `SUFFICES ASSUME H₁, …, Hₖ PROVE F` with several decided assumptions is the components
instance (`Steps.Statement.valid_of_sufficesComponents`): each `Hᵢ` is its own fact of the rest of
the block, keyed in the front end by its own projected unit, under `LeafScope.LeafPolicy.sequent`.
A named `<n>l. SUFFICES ASSUME H₁, …, Hₖ PROVE F` is the conjunction instance
(`Steps.Statement.valid_of_namedSufficesSequent`), with the reference's two readings of `<n>l`:
the conditional in the justification, where plain `BY` is read under
`LeafScope.LeafPolicy.namedSufficient`, and the conjunction of the assumptions (`H` for one) in
the rest of the block, usable only when `<n>l` is cited. A named `CASE P` step is a cut too
(`Steps.Statement.valid_of_caseOf`): its proof proves the goal `G` from `P`, and later leaves
use the branch `P => G`, built in Lean, so the leaf that cites the branches establishes
exhaustiveness. `Steps.Statement.valid_of_cases` states disjunction elimination with a
separate closing obligation. An unnamed `HAVE F` on the goal `H => G` is a cut as well
(`Steps.Statement.valid_of_have`): its implicit proof proves `F` from `H`, the rest of the
block proves `G` with `F` as a fact, under `LeafScope.LeafPolicy.had`, and `H => G` is derived
in Lean from both. A named `<n>l. HAVE F` is read by the reference's exact obligation instead
(`Steps.Statement.valid_of_namedHave`): its implicit proof proves `H => G` from the sequent
`F => G` alone, the rest of the block proves `G` with `F` behind `<n>l`, and the cut is the
`SUFFICES ASSUME F PROVE G` cut on the same obligations. An unnamed `HAVE F` can opt into the
same exact obligation (`Steps.Statement.valid_of_exactHave`, `Profile.toProofWith … (exactHave
:= true)`), with the sequent named only by the generated citation and `F` usable under plain
`BY`; both are instances of `Steps.Statement.valid_of_haveCut`. Under the opt-in
`LeafScope.LeafPolicy.namedHad`, plain `BY` is also read in a named `HAVE` continuation, where
`F` (`Origin.namedHad`) is used only when `<n>l` is cited or actively `USE`d
(`Steps.Statement.valid_of_namedHad`, `LeafScope.mem_usableFacts_using`).
`LeafScope.LeafPolicy.or` composes policies without widening either (`LeafScope.reads_or`,
`LeafScope.retained_or`), so one proof can mix exact unnamed and named `HAVE` cuts, each
continuation with its own rule
([mixed example](../../../Silmaril/ProofFormats/TLA/Integer/MixedHave/Examples.lean)).
`Integer.not_valid_of_assignment` refutes an admitted obligation from a kernel-evaluated
assignment.
[Typed encoding](../../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Thms.lean)
· [Parsed example](../../../Silmaril/ProofFormats/TLA/Integer/Examples.lean)
· [TLA+ details](../logic/tla-alethe.md#typed-integer-obligations)

Theory erasure can treat theory atoms as Boolean variables. Show that every
source countermodel gives an assignment satisfying an abstract counterexample
query. Then an UNSAT certificate for that query rules out the countermodel.
An abstract SAT assignment can violate the erased theory. For example, an
assignment can set both `x < 0` and `0 ≤ x` to true if they are represented as
independent Boolean atoms.

`Resolution.Erasure` does this for the SMT assertion fragment read by
`Resolution.Holds`, the backend of the TLA+ Alethe client. `true`, `false`,
`not`, `or` and `and` are connectives and every other S-expression is a theory
atom. Nodes are interned by structural equality of their trees, so each
repeated atom has one DIMACS variable. The Tseitin definitions are signed
clauses over nodes, and the existing `Gentzen.Clausal.encode` maps them to
DIMACS. A valuation `m` of the atoms induces `assignment Γ m`, which gives an
atom's variable the value `m a` (`assignment_atom`). When `m` satisfies the
assertions, this assignment satisfies the emitted CNF (`eval_assignment`).
`Erasure.reduction` is the resulting `SoundReduction` from `Refutation.Unsat
Holds` to `SAT.CNF.Unsat`, and an LRAT certificate closes it through the
existing checker. The converse is not stated.
[Theory erasure](../../../Silmaril/Logic/Consequence/Resolution/Erasure/Thms.lean) ·
[TLA+ client](../logic/tla-alethe.md#theory-erasure-to-lrat)

The UFLIA clausification uses Std's cached and-inverter graph and its Tseitin
encoder, with typed theory atoms. It also emits `SAT.CNF` through
`Clausification.unsatReduction`.
[UFLIA clausification](../../../Silmaril/Logic/Smt/DPLLT/Clausification/Thms.lean)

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
lake build --wfail +Silmaril.Logic.Reduction.Examples +Silmaril.ProofFormats.TLA.Erasure.Examples \
  +Silmaril.Logic.Smt.DPLLT.Mixed.Example.Audits +Silmaril.Logic.Smt.DPLLT.Clausification.Direct.Tests
```
