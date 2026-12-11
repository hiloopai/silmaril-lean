# Nelson–Oppen combination in Silmaril

Import `Silmaril.Logic.Smt.NelsonOppen` for the public API. The development works in the existing
many-sorted first-order logic with equality. It formalizes the arrangement-based combination
method and exposes both satisfiability criteria and certificate checkers. A client supplies the
component theories and, for an executable engine, the component decisions or checkers.
[Nelson and Oppen, *Simplification by Cooperating Decision Procedures*](https://doi.org/10.1145/357073.357079)

## Fixed sorts, purification, and composition

`Language S` gives each operation and relation its own typed profile over the common sort
type `S`. The sum takes the disjoint union of the symbols at each profile. Both inclusions fix
the sorts, and logical equality is common. `glue` puts the two interpretations on the left
carriers by transporting the right one along supplied sortwise equivalences.
`formula_holds_transport` covers open formulas, including binders, and `models_glue_iff`
covers arbitrary sets of FOL sentences.
[Signature](../Silmaril/Logic/Smt/NelsonOppen/Signature.lean) · [Transport and gluing](../Silmaril/Logic/Smt/NelsonOppen/Glue.lean)

A `Literal` has a sign and an equality or relation atom. `purify` accepts a finite conjunction
of such literals in one sorted context. It introduces a fresh variable at each application
occurrence, processes arguments before their parent, and assigns the defining equations to
the symbol's side. The resulting formula lists share one extended context.
`purify_holds_iff` relates assignments in the original scope to extensions satisfying both
lists in the reducts of the same model. `purify_quantifierFree` shows that both lists are
quantifier-free. `sideSat_literals_iff_combinedSat_purify` states the corresponding
satisfiability equivalence with arbitrary tagged background theories.
[Purification](../Silmaril/Logic/Smt/NelsonOppen/Purification/Thms.lean) · [Quantifier-free output](../Silmaril/Logic/Smt/NelsonOppen/Purification/QuantifierFree/Thms.lean) · [Composition interface](../Silmaril/Logic/Smt/NelsonOppen/Purification/Composition/Thms.lean)

`combinedSat_iff_equicardinalSat` characterizes a combined model by two component models
with equivalent carriers **at every common sort** and assignments with the same equality
pattern on each finite sort fiber. `exists_equiv_align` adjusts the supplied equivalences
to align all the variable values. The base FOL structures allow empty carriers.
This general many-sorted result uses explicit sortwise carrier alignment.
[Composition](../Silmaril/Logic/Smt/NelsonOppen/Composition/Thms.lean) · [Arrangements](../Silmaril/Logic/Smt/NelsonOppen/Arrangement/Thms.lean)

## Arrangements and engines

An arrangement assigns equality or disequality to every ordered pair of variables of the
same sort, subject to the equivalence laws. `Arrangement.holds_formula_iff` checks the rendered
conjunction against the assignment's equality pattern. `Arrangement.enumerate` exhaustively
filters Boolean matrices. With `kₛ` active variables of sort `s`, it considers
`2^(Σₛ kₛ²)` candidate matrices before filtering, including diagonal entries and both
pair orientations. Pair count is bounded by the square of the context length. The sort
type itself can be infinite and must have decidable equality. The empty context has one
arrangement. Purification can increase the context size by one variable per application.
[Enumeration code](../Silmaril/Logic/Smt/NelsonOppen/Arrangement/Defs.lean) · [Checked arrangement examples](../Silmaril/Logic/Smt/NelsonOppen/Arrangement/Examples.lean)

- **Decision.** `decideCombinedSat` needs two genuine `Decidable` component tests for each
  augmented problem and `CardinalAvailable` for both theories on the same prescribed
  sortwise carrier family. This property quantifies over satisfiable local formula lists,
  including the lists augmented by an arrangement. The procedure succeeds exactly when
  some enumerated arrangement has satisfiable components. [Search](../Silmaril/Logic/Smt/NelsonOppen/Search/Thms.lean)
- **Refutation.** `refutationChecker` uses sound local checkers. For every enumerated
  arrangement it requires accepted evidence refuting one augmented component. A missing
  entry or rejected proof leaves the query unresolved. Acceptance proves combined
  unsatisfiability without any cardinal-availability or local completeness premise.
  `arrangementReduction_complete` is a semantic converse under common cardinal availability.
  Effective evidence generation is a separate obligation of the caller. The pure example
  uses a local checker for explicit falsity and tests acceptance, missing evidence, and rejection.
  [Refutation checker](../Silmaril/Logic/Smt/NelsonOppen/Search/Refutation/Thms.lean) · [Checked search examples](../Silmaril/Logic/Smt/NelsonOppen/Search/Examples.lean)

The mixed-input entry point `checkMixedUnsat` purifies the signed atoms, checks the evidence
at the generated scope, and returns a room-level certified UNSAT result on acceptance.
It returns `none` when the supplied evidence leaves the query unresolved.
Its sentence set contains both tagged background theories and one existentially closed
conjunction. `satisfiable_mixedSentences_iff` relates this sentence view to the open input.
`mixedRefutationChecker` takes local checker families indexed by the generated context.
`decideMixedSat` additionally needs decisions for the augmented component problems and
common carrier availability. In the checked mixed example, the empty theories admit a model
of `P(x) ∧ ¬P(f(x))`. Adding the left axiom `∀ x, f(x) = x` gives a refutation. The left
branch is refuted when the arrangement separates the application result from `x`, and the right
branch is refuted when it identifies them.
[Mixed search](../Silmaril/Logic/Smt/NelsonOppen/Search/Mixed/Thms.lean) · [Mixed checker example](../Silmaril/Logic/Smt/NelsonOppen/Search/Mixed/Examples.lean)

## Classical countable specialization

`StableInfinite.StablyInfinite` asks that a finite quantifier-free conjunction satisfiable in
a nonempty theory model have an infinite theory model. The theory itself can contain arbitrary
FOL sentences. With one sort and countably many tagged symbols, `StableInfinite.normalize`
uses downward Löwenheim–Skolem to obtain a model on `Nat` whose elementary embedding
retains all values of the chosen valuation. `natModelProperty_of_stablyInfinite` applies
normalization to the infinite model supplied by the theory property.
The normalization theorem uses a subsingleton sort type with a chosen inhabitant.
The many-sorted theorem takes carrier equivalences directly.
[Normalization](../Silmaril/Logic/Smt/NelsonOppen/StableInfinite/Thms.lean)

`Classic.classicalCombinedSat_iff_arrangements` packages the nonempty convention as
`ClassicalSideSat` and `ClassicalCombinedSat`. It takes countability and stable infiniteness
of each component, with quantifier-free lists in a single common sort.
`Classic.stablyInfinite_empty` proves stable infiniteness of the empty theory over any
single-sorted signature. The checked example `disjointUninterpreted` starts with a Boolean
carrier for the function component and a natural-number carrier for the predicate component.
It combines `f(x) = y`, `x ≠ y`, `P(x)`, and `¬P(y)` by the classical theorem.
[Classic corollary](../Silmaril/Logic/Smt/NelsonOppen/Classic/Thms.lean) · [Classic example](../Silmaril/Logic/Smt/NelsonOppen/Classic/Examples.lean)

## Strongly polite and shiny theories

The properties use quantifier-free queries in explicit finite contexts and allow arbitrary
FOL background sentences. All sorts are common. `Properties.Smooth` preserves
satisfiability when each carrier embeds in a proposed larger carrier.
A `WitnessTransform` provides an existentially extended query equivalent in each
theory model with the original variable values fixed. `FinitelyWitnessed` requires a model in which the variables of
each sort cover that whole carrier. `Polite` combines smoothness and finite witnessability.
`StronglyPolite` requires the **same** transform to yield finite witnesses even after an
arbitrary arrangement, including across an injective, sort-preserving renaming into a
larger context. `polite_transfer` grows the finite witnessed carriers to the other
side's sizes and aligns the arrangement. `combinedSat_iff_polite` combines one strongly
polite side with an arbitrary other theory over the common sorts.
[Properties](../Silmaril/Logic/Smt/NelsonOppen/Properties/Defs.lean) · [Polite theory properties](https://doi.org/10.1007/s10817-025-09746-5)

`Properties.Shiny` uses `Unit` as the sort type and requires nonempty models, smoothness,
stable finiteness, and a minimum-size function correct on satisfiable queries. Stable
finiteness gives an attained finite minimum via `StablyFinite.exists_minimum`.
`MinimumProcedure` supplies the value with correctness conditional on satisfiability. `combinedSat_iff_shiny` tests satisfiability of the local query
augmented by the arrangement, then asks for a model of the other augmented query with an
embedding of that minimum finite carrier. The other carrier can be infinite.
[Combination theorems](../Silmaril/Logic/Smt/NelsonOppen/Properties/Thms.lean) · [Shiny theories](https://doi.org/10.1007/s10817-005-5204-9)

The equality-only examples enforce nonemptiness. The executable minimum is one for the
closed truth query and two for two distinct variables. A second signature requires three
distinct constants. The polite example grows the covered model, and the shiny example
checks the minimum-size bound against the three-element carrier.
[Checked properties examples](../Silmaril/Logic/Smt/NelsonOppen/Properties/Examples.lean)

## Abstract typed ground UFLIA

`UfliaBridge` takes the ground syntax and model semantics from `Uflia.Defs`. The left tag
holds arbitrary UF symbols and the right tag holds the built-in operations. Both relation
families are empty. `translateTerm` preserves the sort, and `translateAssertion` gives a
positive equality between the translated Boolean term and the built-in `true`.
`eval_translateTerm`, `holds_translateAssertion` and `models_query_iff` prove the semantics
of the translation. [Bridge definitions](../Silmaril/Logic/Smt/NelsonOppen/UfliaBridge/Defs.lean) · [Bridge theorems](../Silmaril/Logic/Smt/NelsonOppen/UfliaBridge/Thms.lean)

`sat_iff_exists_standard_model` uses `IsStandard`. The right reduct must agree exactly with
the built-in interpretation on Bool, Int, and nonempty user carriers. The proof reconstructs
a UFLIA model from these carriers and the arbitrary left operations. An unrestricted FOL
refutation is sufficient for UFLIA unsatisfiability by `unsat_of_query_unsat`. The unrestricted
translation of `[false]` has a one-point FOL model. The same UFLIA problem is unsatisfiable.
`unsat_of_query_with_builtin_theory_unsat` allows right-side sentences validated in every
standard built-in reduct. Checked examples use integer addition by zero and distinct Boolean
literals.
[Background sentences](../Silmaril/Logic/Smt/NelsonOppen/UfliaBridge/Background.lean) · [Mixed nesting and refutation examples](../Silmaril/Logic/Smt/NelsonOppen/UfliaBridge/Examples.lean)

For certificates, `UfliaBridge.mixedInput` translates the problem to signed ground
equality literals and `holds_mixedInput_iff` relates those literals to the source
problem in each glued standard model. `UfliaBridge.refutationChecker` takes decidable
equality on user sort names and sound local checkers for every generated context.
The UF background theory is empty. The caller supplies the right theory and
`ValidBuiltinTheory`, which verifies all its sentences on every standard built-in
structure. The right theory can also be empty. The evidence chooses a side and
provides an accepted certificate for every arrangement.

Acceptance certifies `Uflia.Problem.Unsat` via `unsat_of_mixedSentences_unsat`.
Missing or rejected evidence leaves the source problem unresolved. The checked example refutes `f (0 + 0) < f 0` using addition by zero, UF congruence, and strict-order
irreflexivity. It proves acceptance separately for each arrangement. A separate guard
checks rejection of missing evidence.
[Typed refutation API](../Silmaril/Logic/Smt/NelsonOppen/UfliaBridge/Refutation/Thms.lean) · [Checked example](../Silmaril/Proofs/Logic/Smt/NelsonOppen/UfliaBridge/Refutation/Example.lean)

The nonclausal DPLL(T) runner uses this checker through `TheoryOracle.ofUfliaRefutations`
from `Silmaril.Logic.Smt.DPLLT.Calculus.Uflia.Thms`. Supply a provider indexed by
`σ.toUflia` for the signed original-atom trail projected by `Clausification.Adapter`.
`Adapter.proveEntailment` uses the resulting refutation to prove the original ground goal.
The integration example checks the projection of a Tseitin leaf and reuses the local mixed
fixture on each arrangement of that exact query. Withholding the receipt leaves the original
query unknown. The refutation checker supplies UNSAT receipts. A SAT path needs an original
model of the trail and must preserve the standard built-ins when combining component models.
[End-to-end guide](projects/logic/proof-producing-solvers.md#checked-refutation-of-an-original-ground-goal) · [Checked integration](../Silmaril/Logic/Smt/DPLLT/Clausification/Adapter/Uflia/Examples.lean)

## Check the interfaces, examples, and axioms

```sh
targets='+Silmaril.Logic.Smt.NelsonOppen +Silmaril.Logic.Smt.NelsonOppen.Examples +Silmaril.Logic.Smt.NelsonOppen.Audits'
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
```

The public import loads the API. Build the examples and audits to check the executable
fixtures and the guarded `#print axioms` results. The audited proof families use only the
repository's permitted axioms `propext`, `Classical.choice`, and `Quot.sound`.
[Examples](../Silmaril/Logic/Smt/NelsonOppen/Examples.lean) · [Aggregate audit](../Silmaril/Logic/Smt/NelsonOppen/Audits.lean)
