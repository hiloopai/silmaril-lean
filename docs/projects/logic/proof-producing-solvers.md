# Proof-producing solvers

A solver integration starts with a sentence set and a model class. Keep that
input fixed when checking evidence, then apply the theorem that transports the
checked result back to the source judgment. Search, evidence replay and
semantic completeness have separate interfaces.

## Present a problem and consume a Room answer

- **With satisfaction alone.** An institution assigns a `Room` to each
  signature. A `Presentation I` fixes a signature and background axioms.
  `Presentation.Entails` and `Presentation.Unsatisfiable` interpret local
  assumptions together with those axioms. For a room whose models already
  satisfy the axioms, use `Spec.institution` and move between that room and the
  ambient problem with `Spec.entails_iff` or `Spec.unsatisfiable_iff`.
  [Presentations](../../../Silmaril/Logic/Institution/Theory.lean) ·
  [Semantic operations](../../../Silmaril/Logic/Institution/Solving/Defs.lean) ·
  [Restriction laws](../../../Silmaril/Logic/Institution/Specification/Thms.lean)
- **With a calculus.** Given an institution's `Metatheory.LogicalSystem`,
  `L.DerivesOver P Γ φ` uses the axioms of `P` and the premises `Γ`.
  `L.derivesOver_sound` takes the calculus's soundness proof and yields
  `P.Entails Γ φ`. For a calculus indexed by presentations, use
  `L.onPresentations` and `onPresentations_sound`. The examples show a
  propositional model-class refutation and a HOL Light derivation over axioms.
  [Derivability](../../../Silmaril/Logic/Institution/Solving/Thms.lean) ·
  [Lifted calculus](../../../Silmaril/Logic/Institution/Specification/Logic/Thms.lean) ·
  [Examples](../../../Silmaril/Logic/Institution/Specification/Examples.lean)
- **At the evidence boundary.** For a room `R`, `R.Satisfiable Γ` and
  `R.Unsatisfiable Γ` are propositions. An `R.Certificate Γ` contains
  either `.sat` with an actual model and its satisfaction proof or `.unsat`
  with a refutation. `Room.CertifiedResult` wraps that evidence in `Option`.
  `Room.checkModel` and `Room.checkUnsat` turn an accepted `SoundChecker`
  check into the corresponding certificate. Rejection or an unanswered query
  gives `none` (unknown), with no semantic conclusion.
  [Judgments and certificates](../../../Silmaril/Logic/Inst/Satisfiability/Defs.lean) ·
  [Checker contract](../../../Silmaril/Logic/Checker/Defs.lean) ·
  [Room adapters](../../../Silmaril/Logic/Institution/Solving/Defs.lean)

Acceptance proves the indexed judgment even when the evidence producer is
incomplete or can time out. A decision procedure needs a conclusive answer
on every input in its claimed fragment.

The nonhalting room makes the distinction concrete. A singleton asserting that
a program does not halt on zero is SAT exactly when it does not halt and UNSAT
exactly when it halts. `Nonhalting.no_computable_sat_decider` and
`no_computable_unsat_decider` rule out total computable decisions. A checked
`HaltWitness` still refutes the singleton, and `refuteWithin_eventually`
guarantees sufficient fuel for each UNSAT input. The two-successor example
returns unknown at fuel one and a refutation at fuel two.
[Theorems](../../../Silmaril/Logic/Institution/Solving/Nonhalting/Thms.lean) ·
[Example](../../../Silmaril/Logic/Institution/Solving/Nonhalting/Examples.lean) ·
[#5739](https://github.com/hiloopai/silmaril-lean/pull/5739)

## Theorem queries and external proof replay

`ATP.Problem` adds a finite list of local assumptions and a goal to a
presentation. For a satisfiability goal, its refutation sentences are the
axioms and assumptions. For a theorem goal, `Problem.refutation` also inserts
the chosen negation of the conclusion. Apply `Problem.valid_of_refutation`
after replay to prove entailment. It needs every countermodel to satisfy the
chosen negation. The converse needs every model of the negation to falsify the
conclusion. `Uflia.Convention.valid_iff_refutation` proves both directions
for the built-in negation of ground UFLIA.
[ATP laws](../../../Silmaril/Logic/ATP/Thms.lean) ·
[UFLIA specialization](../../../Silmaril/Logic/Smt/Convention/Thms.lean) ·
[#5741](https://github.com/hiloopai/silmaril-lean/pull/5741)

- **SAT/LRAT.** Compose `ATP.clausalReduction` with
  `ATP.LRAT.dimacsReduction`, then replay with `ATP.LRAT.checker`.
  Each source model must satisfy the emitted signed clauses under its atom
  interpretation. DIMACS numbering must be nonzero and injective on their
  support. `SoundReduction.certifyChecked` lifts accepted evidence for
  the generated obligations back to the source refutation. The example
  proves that the positive unit entails itself by replaying a refutation
  of the positive and negative units together. An equivalence would also
  need reconstruction of source models.
  [LRAT example](../../../Silmaril/Logic/ATP/LRAT/Examples.lean)
- **UFLIA/Alethe.** Supply an assertion encoding and a `PreservesModels`
  proof to `Alethe.Convention.checker`. Each source model must induce a
  propositional valuation satisfying the emitted assertions. The checker
  replays the supported propositional Alethe rules against those assertions.
  Arithmetic comparisons and equalities can be opaque atoms. Theory-lemma
  replay and general SMT-LIB translation are outside this adapter's scope.
  [Alethe example](../../../Silmaril/ProofFormats/Alethe/Convention/Examples.lean)

A future superposition backend can reuse typed FOL syntax, signed clauses
universally closed over assignments, and indexed derivation lines. It would
need its own ordering, selection, substitution and sound inference rules.
[ATP conventions](atp-conventions.md#primitives-for-a-superposition-backend)

## Ground SMT search and clausification

- **Clausal DPLL(T).** In `DPLLT.Calculus` the finite `AtomMap` interprets
  every clause variable as a typed ground UFLIA formula. `TheoryOracle`
  consumes a signed trail and may return a `Room.Certificate` for
  `trailTheory`. `Derivation.sound` interprets a checked derivation, and
  `Derivation.sat_model` and `Derivation.unsat` expose its conclusions.
  The calculus supports theory propagation and learning. Its `complete`
  theorem requires an oracle receipt on every total trail.
  [Calculus](dpllt-calculus.md) ·
  [#5728](https://github.com/hiloopai/silmaril-lean/pull/5728)
- **Executable clausal search.** `Search.solve oracle F` propagates Boolean
  units, splits on fresh atoms and queries the oracle at surviving total
  trails. `Search.solve_sound` holds for every returned answer, and
  `Search.toCertificate` packages it for `Search.problemTheory F`.
  `Search.solve` returns `none` if it has no certified answer.
  Search decreases the number of fresh atoms and requires the oracle calls
  to return for an executable run. `Search.solve_isSome` requires a receipt
  at every live leaf. `Search.solve_unsat_iff` characterizes a refutation by
  oracle coverage of all live leaves with UNSAT receipts.
  [Search](dpllt-calculus.md#executable-reference-search) ·
  [#5756](https://github.com/hiloopai/silmaril-lean/pull/5756)
- **AIG/Tseitin front end.** `Clausification.skeleton` takes ground UFLIA
  assertions, extracts Boolean structure and emits a DIMACS CNF via an
  and-inverter graph. Comparisons, non-Boolean equality and Boolean-valued
  uninterpreted applications are kept as atoms. `Skeleton.extend` extends
  source atom values to gate variables. In the reverse direction,
  `holds_of_cnf` needs a UFLIA model realizing the CNF assignment's atom
  values. `Skeleton.projectTrail` selects just the theory literals, and
  `unsat_of_learned_unsat` lifts a Boolean refutation with theory-valid
  learned clauses.
  [Clausification and LRAT examples](dpllt-clausification.md) ·
  [#5768](https://github.com/hiloopai/silmaril-lean/pull/5768)
- **Nonclausal DPLL(T).** `Clausification.Adapter.solve` runs the existing
  executable search on the clauses it receives from the AIG/Tseitin front end.
  The checked oracle receives signed original atoms. A SAT answer gives a model
  of the original room, and an UNSAT answer refutes the original assertions.
  The empty option reports unknown. Definitive answers on total original
  trails give completeness. `Adapter.proveEntailment` discharges a finite
  ground theorem query by refuting the premises with the negated goal.
  [Adapter contracts and regressions](dpllt-clausification.md#semantics-and-solver-boundary) ·
  [Runner #5798](https://github.com/hiloopai/silmaril-lean/pull/5798)
- **Ground EUF evidence.** An `Euf.Problem` holds typed equalities and
  disequalities. `checkConflict` replays an e-graph equality receipt against
  the equalities and a selected disequality. Acceptance yields
  `checkConflict_collapsed` and `checkConflict_sound`. For
  `Problem.UsesUserSorts`, which restricts every subterm to uninterpreted
  sorts, the quotient by congruence closure gives
  `Problem.sat_iff_not_collapsed` and `Problem.unsat_iff_collapsed`.
  These are semantic characterizations. The checker consumes supplied
  evidence. An aligned trail can use
  `DPLLT.valid_blockingClause_of_euf_collapsed` to turn the collapsed
  disequality into a theory-valid clause.
  [EUF theorems](../../../Silmaril/Logic/Smt/Euf/Thms.lean) ·
  [Trail adapter](../../../Silmaril/Logic/Smt/DPLLT/Euf/Thms.lean) ·
  [#5702](https://github.com/hiloopai/silmaril-lean/pull/5702) ·
  [#5736](https://github.com/hiloopai/silmaril-lean/pull/5736)

## Tableaux and integer certificates

- **Propositional tableaux.** Start with `Branch.ofEntailment Γ φ`
  (true premises and false conclusion), replay a closing tree with
  `Certificate.check`, and apply `Certificate.check_entails`.
  `Branch.findCertificate` terminates by decreasing pending formula
  size. With decidable atom equality, `some` supplies an accepted tree and
  `none` implies a satisfying valuation for the branch. This `none`
  therefore implies a countermodel for the entailment query.
  [Propositional tableaux](propositional-tableaux.md) ·
  [#5713](https://github.com/hiloopai/silmaril-lean/pull/5713) ·
  [#5720](https://github.com/hiloopai/silmaril-lean/pull/5720)
- **Signed first-order tableaux.** In the many-sorted FOL room, build local
  `Expansion` evidence. Gamma rules for true universals and false
  existentials take a term of the required sort and retain the quantified
  formula. Delta rules for false universals and true existentials open
  a fresh typed variable, weakening the old branch. Close complementary
  signs with `Branch.clash`, pull closure back through `Expansion.refute`,
  and turn closure of a closed entailment branch into entailment via
  `Branch.unsatisfiable_ofEntailment_iff`. The examples exercise all
  four quantifier rules and show why witness reuse is unsound. The API
  proves local rule soundness and leaves proof search to the caller.
  [Rule headers](../../../Silmaril/Logic/Tableau/FirstOrder/Thms.lean) ·
  [Examples](../../../Silmaril/Logic/Tableau/FirstOrder/Tests.lean) ·
  [#5752](https://github.com/hiloopai/silmaril-lean/pull/5752)
- **Integer linear feasibility.** The separate `LinArith.Integer` path
  checks conjunctions of sparse non-strict integer inequalities.
  `checkAssignment_sound` certifies feasibility. For infeasibility,
  `checkSplit_sound` takes acceptance of one exhaustive integer split
  with rational Farkas weights on both branches. The rational relaxation
  of `2x = 1` has the witness `x = 1/2`. Over integers the split
  `x ≤ 0` or `x ≥ 1` lets the two rational contradictions prove
  `halfIntegral_infeasible`. The checkers consume supplied certificates
  for feasibility and infeasibility. Search, optimization and proof
  completeness are outside their scope.
  [Integer examples](../../../Silmaril/Logic/LinArith/Integer/Examples.lean) ·
  [#5708](https://github.com/hiloopai/silmaril-lean/pull/5708)

## Nelson–Oppen combination

Import `Silmaril.Logic.Smt.NelsonOppen` for the checked combination API.
[Canonical guide](../../nelson-oppen.md) ·
[Public umbrella #5796](https://github.com/hiloopai/silmaril-lean/pull/5796)

For two tagged languages over the same sorts, `purify` separates a mixed
conjunction of signed atoms into pure formula lists in an extended scope.
`sideSat_literals_iff_combinedSat_purify` gives their semantic equivalence.
`Arrangement.enumerate` covers all sortwise equality patterns on the scoped
variables. `checkMixedUnsat` lifts checked component refutations, one side
per arrangement, to a certificate for the original FOL room. Its soundness
uses the supplied side checkers' soundness. For the full decision direction,
`decideMixedSat` needs `CardinalAvailable` on common sortwise carriers and
actual decisions for the augmented component queries.
[Purification](../../../Silmaril/Logic/Smt/NelsonOppen/Purification/Composition/Thms.lean) ·
[Arrangements](../../../Silmaril/Logic/Smt/NelsonOppen/Arrangement/Thms.lean) ·
[Combination](../../../Silmaril/Logic/Smt/NelsonOppen/Search/Thms.lean) ·
[Mixed search](../../../Silmaril/Logic/Smt/NelsonOppen/Search/Mixed/Thms.lean)

- **Classical single-sorted combination.** The stable-infiniteness path
  uses countable signatures and quantifier-free queries. It treats the
  selected sort as nonempty even for an empty shared context and normalizes
  both components to `Nat`. Use `Classic.Thms` and
  `Classic.classicalCombinedSat_iff_arrangements`.
  [Stable infiniteness](../../../Silmaril/Logic/Smt/NelsonOppen/StableInfinite/Thms.lean) ·
  [Landed classical corollary #5748](https://github.com/hiloopai/silmaril-lean/pull/5748) ·
  [Canonical #5760](https://github.com/hiloopai/silmaril-lean/pull/5760) ·
  [Retirement #5769](https://github.com/hiloopai/silmaril-lean/pull/5769)
- **Shiny and strongly polite combination.** In `Properties.Thms`,
  `combinedSat_iff_polite` uses one `StronglyPolite` side over all common
  sorts. Its witness transform extends the scope before arrangement
  enumeration. Strong finite witnessability covers the augmented query,
  and smoothness matches the other side's carriers. The single-sorted
  `combinedSat_iff_shiny` uses the `Shiny` side's `MinimumProcedure`
  on satisfiable augmented queries and requires the other side to realize
  the arrangement at or above that cardinality. These equivalences expose
  component obligations for a solver.
  [Properties theorems](../../../Silmaril/Logic/Smt/NelsonOppen/Properties/Thms.lean) ·
  [#5759](https://github.com/hiloopai/silmaril-lean/pull/5759)

The typed `UfliaBridge` encodes each ground Boolean assertion as equality
with built-in true over tagged UF and built-in operations.
`sat_iff_exists_standard_model` is exact on the `IsStandard` class with
the prescribed Bool/Int interpretations and nonempty user carriers.
`unsat_of_query_unsat` lifts a refutation valid in all FOL structures.
`unsat_of_query_with_builtin_theory_unsat` permits background sentences
validated by every standard built-in structure. An unrestricted FOL model
can satisfy the translation of `[false]`. Use the standard-class
equivalence to transfer SAT back.
[Bridge theorems](../../../Silmaril/Logic/Smt/NelsonOppen/UfliaBridge/Thms.lean) ·
[Bridge examples](../../../Silmaril/Logic/Smt/NelsonOppen/UfliaBridge/Examples.lean) ·
[#5743](https://github.com/hiloopai/silmaril-lean/pull/5743)

For checked UNSAT of a typed problem, `UfliaBridge.refutationChecker` sends
`mixedInput` to the same purification and arrangement checker. It takes
decidable equality on user sort names, local checkers and evidence, with
an empty UF background and a `ValidBuiltinTheory` proof for the chosen
built-in background. Acceptance certifies `Uflia.Problem.Unsat`. Rejection
is inconclusive, and a decision procedure would need complete components
and a SAT direction.
[Typed refutation checker](../../../Silmaril/Logic/Smt/NelsonOppen/UfliaBridge/Refutation/Thms.lean) ·
[#5781](https://github.com/hiloopai/silmaril-lean/pull/5781)

## Checked refutation of an original ground goal

Import `Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Thms` for `Adapter.solve`
and `Adapter.proveEntailment`, and `Silmaril.Logic.Smt.DPLLT.Calculus.Uflia.Thms`
for `TheoryOracle.ofUfliaRefutations`. Build the skeleton of `Adapter.negatedGoal Γ goal`
with the same atom test passed to the runner. Instantiate the oracle on that skeleton's
original atom table using `UfliaBridge.refutationChecker` and a provider of
`Option (Evidence … σ.toUflia)` for each projected trail `σ`. `Trail.toUflia` preserves
order and uses built-in negation for negative signs. An accepted check refutes the exact
trail theory. `Adapter.proveEntailment` turns a refutation of the source assertions into
entailment in the original UFLIA room.
[Clausal oracle #5809](https://github.com/hiloopai/silmaril-lean/pull/5809) ·
[Runner handoff](https://github.com/hiloopai/silmaril-lean/pull/5798#issuecomment-7272480965)

The checked example proves `⊨ ¬ (f (0 + 0) < f 0 ∧ 0 = 0)`. The negated goal emits
a Tseitin gate whose output and both comparison atoms can all be true in the Boolean CNF.
Unit propagation reaches one live leaf. Its guarded projection sends `[0 = 0, f (0 + 0) < f 0]`
to the theory checker. The proof restricts each arrangement to the earlier mixed fixture and
weakens its local receipt to the full query. Withholding that receipt makes `Adapter.solve`
return unknown for the same assertions.
[Entailment and unknown](../../../Silmaril/Logic/Smt/DPLLT/Clausification/Adapter/Uflia/Examples.lean) ·
[Projection regression](../../../Silmaril/Proofs/Logic/Smt/DPLLT/Clausification/Adapter/Uflia.lean) ·
[Guarded audit](../../../Silmaril/Logic/Smt/DPLLT/Clausification/Adapter/Uflia/Audits.lean) ·
[Single-atom regression #5822](https://github.com/hiloopai/silmaril-lean/pull/5822)

The reference Boolean search assigns at most the number of original and auxiliary variables
on each branch and can explore exponentially many leaves. For each typed theory query,
purification introduces fresh variables by application occurrence. The arrangement checker
can enumerate `2^(Σₛ kₛ²)` matrices before filtering, where `kₛ` counts variables of sort `s`.
The singleton mixed fixture has 40 matrix bits and the exact projected conjunction has 80.
The examples prove acceptance per arrangement. The clausal regression also executes a reduced
four-bit checker. This UNSAT-only oracle leaves missing or rejected evidence unresolved.
A SAT receipt requires an original UFLIA model realizing every signed atom in the trail. A total
solver must cover each live leaf with a checked model or refutation. For SAT reconstruction via
Nelson–Oppen, the component procedures also need compatible carriers and a combined model with
the standard Bool and Int interpretations.
[Arrangement bounds and SAT obligations](../../nelson-oppen.md#arrangements-and-engines)

## Run the checked examples

From the repository root with the pinned Lean toolchain, run `make check-proof-solvers`.
It runs the repository's `make check` with `PROOF_SOLVER_TARGETS` as the Lake target list.
The strict build covers SAT/LRAT, ATP and Alethe, both tableaux, finite EUF, clausal and
nonclausal DPLL(T), the Nelson–Oppen API, examples and audits including the typed UFLIA
bridge, presentations and nonhalting, and integer linear certificates. The default
`make check` includes these targets alongside the repository's other suites.
[Exact target list](../../../Makefile)
