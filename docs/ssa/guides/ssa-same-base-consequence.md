# Do monadic and categorical SSA models have the same consequences?

**No, even over Set and with a finite signature.** A countable family
of closed equations entails a closed loop equation in every strong
Elgot monad on Set. An indexed Elgot Freyd model on the very same
base satisfies the family and refutes the equation. For pure value
equality, the two consequence relations agree on every base.

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)
wrote the calculi, iteration laws, relational semantics and SSA
translations in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
The reduced power, counterexample and consequence proofs here are
new Silmaril work. They answer the [Kleisli image question](ssa-kleisli-image.md#can-equations-detect-membership)
for arbitrary premises. The port is unchanged.

## The equation

There is one freely interpreted sort `A`, two pure instructions
`start : 1 → A` and `next : A → A`, and an effectful instruction
`step : A → 1 + A`. Write `a₀ = start(())` and
`aₙ₊₁ = next(aₙ)`. A left tag returns and a right tag continues.

| Sentence | Left operand | Right operand |
| --- | --- | --- |
| `Orbit.test n` for each natural number n | Bind `aₙ` to x and run `step(x)` | Bind `aₙ` to x and return `inr(next(x))` |
| `Orbit.conclusion` | Loop from `a₀` with body `step(x)` | Loop from `a₀` with body `inr(next(x))` |

These are [native λ_iter terms](../../../Silmaril/SSA/SameBaseConsequence/Defs.lean)
at impure grade with identity links. Equality compares the entire
denotations. The conclusion has empty input context and unit result.
There is no natural number type or assumed induction principle in the
signature. The named states can repeat and need not exhaust the sort.

## Why the models disagree

In a monadic model, a computation with result B is a function into
`T B`. Pull both bodies back to the external countable set along
`n ↦ aₙ`. The tests give equality of those functions at every n
(`along_of_tests`). Both bodies now simulate the same successor loop
on the countable set. Krishnaswami's uniformity law gives equality of
the loops started at zero (`sat_of_along`). This argument does not
choose a least fixed point.

For the [countermodel](../../../Silmaril/SSA/SameBaseConsequence/Models.lean),
interpret the sort by the natural numbers, with zero and successor.
In coordinate k use Krishnaswami's relation model. The step continues
everywhere except at k, where it returns unit. The first loop therefore
returns unit after k continuations. The second has no finite returning run.

Now take sequences of whole relations modulo eventual equality. Every
operation, including iteration, acts coordinatewise. [`reducedPower`](../../../Silmaril/SSA/SameBaseConsequence/ReducedPower.lean)
proves the indexed Elgot laws for any filter, using Mathlib's
`Filter.Germ`. In particular, the hypothesis of uniformity gives a
large set of coordinates on which the entire simulation holds. The
coordinate law applies throughout that set.

For each n the test holds at all k greater than n. The conclusion
fails at **every** k. Pulling back the bodies to the entire orbit
would require a *single* eventual agreement bound for all n. No such
bound exists. This distinguishes `movingExit` from the earlier
stationary sequences, where equality requires agreement at every
coordinate.

## Scope and sharpness

Fix `V` with a cartesian monoidal category and `SSA.Distributive`.
Compare `F.categoricalIsos V` with `F.monadicIsos V`, using the pure
hom universe for computations. Both quantify over all backgrounds of
the indicated kind, all interpretations of the primitive symbols and
all choices of the sort objects. Model arrows are the existing
iteration-preserving interpretation isomorphisms.
`Freyd.Fragment.entails_discrete_iff` gives the same entailment for
the discrete family of interpretations.

* `Orbit.separation` works with `V = Type u` for every u.
  `monadic_satisfiable` realizes the premises using the powerset
  representation. `coordinate_test` and `coordinate_fails` show
  that omitting just test k admits a representable countermodel.
* `Orbit.monadic_subset_iff` says that among subsets of these premises
  **only the whole set** entails the conclusion monadically.
  `premises_countable`, `premises_infinite` and `no_finite_subset`
  establish noncompactness. A [different rewrite](ssa-finite-consequence.md)
  separates consequence with one premise at this signature.
  [Rescan elimination](ssa-unconditional-consequence.md) separates
  premise-free validity at the original factorial signature.
* `Orbit.map_separation` works through signature maps with a retraction.
  An arbitrary new vocabulary need not admit a lift of the countermodel.
* `Orbit.label_separation`, `lexical_separation`, `anf_separation`,
  `strict_separation` and `program_separation` translate the premises
  and the conclusion together. [`singleExit_iff`](../../../Silmaril/SSA/SameBaseConsequence/Return.lean)
  reflects equality because the tag into `0 + A` has a left inverse.
  The flat program carries a dominance derivation chosen during erasure.

## When consequence agrees

* `to_monadic` always transports categorical consequence to monadic
  consequence. At a fixed signature and base, `same_consequence_iff`
  characterizes agreement for all premises. Each categorical model's
  theory must be the intersection of the monadic theories containing
  it. The monadic witnesses can differ from sentence to sentence.
* `of_essSurj` and `of_unit_to_zero` give sufficient conditions for
  isomorphism-invariant fragments. Neither is required for the pure
  results below.
* `pure_theory` realizes each whole pure **value** theory in one
  monadic model by retaining the pure primitives and using thin
  effects. `pure_entails_iff` applies on any base, even if the
  signature includes effectful primitives.
* On Set, `grade_entails_iff` and `grade_value_entails_iff` also cover
  **computation** equality at pure grade. A non-thin background
  distinguishes all pure maps by `pure_injective_of_not_thin`.
  Otherwise an input where two maps differ could be used to identify
  two sum tags, hence arbitrary case arms. Thin effects satisfy every
  computation equation. Relations faithfully realize the value
  comparisons at the same signature.

## Public client and checks

```lean
module
import Silmaril.SSA.SameBaseConsequence.Thms

open Silmaril.SSA.SameBaseConsequence.Orbit

example : (monadic Type).Entails premises conclusion ∧
    ¬ (categorical Type).Entails premises conclusion := separation

example : ¬ (monadic Type).Entails (premises \ {test 7}) conclusion :=
  omitted_test (fun _ h => h.1) (k := 7) (fun h => h.2 rfl)
```

See the [client checks](../../../Silmaril/SSA/SameBaseConsequence/Checks.lean)
and the [equation institutions](ssa-equations.md). Source correspondences
in Krishnaswami's *ssa-v2* include `notes/proofs.md` §§1.1–1.9, 3.1, 5,
`lean/SSA/Cat/IndexedFreyd.lean`, `lean/SSA/Model/{Rel,RelMonad,Transport}.lean`
and `lean/SSA/{Trans/Denot,Lex/Syntax,Ord/Strict,Ord/Erase}.lean`.

```sh
lake --wfail build +Silmaril.SSA.SameBaseConsequence.Checks
make check CHECK_TARGETS=+Silmaril.SSA.SameBaseConsequence.Checks
lake env leanchecker --fresh Silmaril.SSA.SameBaseConsequence.Checks
```
