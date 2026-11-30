# Categorical reflection for LambdaSSA and LetIter

**Standard LambdaSSA and historical exact LetIter fail categorical reflection.**
Each public witness combines universal validity with inequivalence at the
original typed endpoints. Both model classes use `Type 1` objects,
`Category.{0}` homs, typing coherence, a central unit, and equality-induced
tensor comparison in strong Elgot Freyd models.

- LambdaSSA's `flatRequest_valid_and_arrow_ne_moved` uses the singleton Unit
  input and Unit exit and the signature with one Unit-to-Unit request. The
  request can have any interpretation admitted by `Valid`. The two regions
  move its binding across a two-label CFG. Their arrows are distinct in
  standard `Paper.TypeCategory`, whose `ofRegion_eq_iff` recovers `Paper.Eqv`.
  [Typed witness and theorem][ssa] · [Model class][ssa-valid] · [Quotient equality][ssa-quot]
- LetIter's `directAbort_valid_and_not_equiv` uses two effectful Unit-to-empty
  instructions indexed by `Bool`. The endpoints have empty free and bound
  contexts, result type Unit, and effect upper bound `true`. The independent
  purity test is `false`. `RepairedLocallySmallValidity` requires primitive
  interpretations to respect that test. The endpoints satisfy this validity
  predicate and fail exact `LocallyNameless.Equiv`.
  `directAbort_ofTerm_eq_sequencedAbort` equates them in the categorical API.
  [Typed endpoints][iter-defs] · [Witness theorem][iter] · [Model class][iter-valid]

For categorical equations on a fixed small LetIter signature, import
`Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Thms`. This is the
recommended default entry point for the empty free context and arbitrary
bound contexts. `Intrinsic.CategoricalEquations.setoid`, `Class`, and `ofTerm`
specialize the existing abort-sequencing quotient. `ofTerm_eq_iff_valid`
characterizes equality by validity on intrinsic endpoints without supplying
typing derivations. `related_of_equiv` and `ofTerm_eq_of_equiv` reuse proofs
from the historical exact relation. [Categorical equation API][iter-api] · [Existing quotient][iter-quot]

The theorem covers the full term grammar at every common endpoint bound `e`.
At `e = ⊤`, `HasType.hasTypeEffect_top` supplies the effect-typing witness.
The primitive purity test `pe` is independent of `e`.
`defaultReflection_iff_abortSequence` identifies the law needed for the
historical exact relation to reflect validity across these fibers.
[Repaired completeness][iter-repaired] · [Exact relation criterion][iter-criterion]

The remaining entry-let errata gap is the product-destructuring counterexample
to the unary `WithEntryLet` repair. The same typed pair is separated by that
repair and derived by the sound `WithBoundEntryEta` extension. Completeness
of a repaired LambdaSSA quotient still requires reflection from a coherent
free model at all typed input and ordered-exit interfaces.
[Thesis region errata][errata] · [Product separation][product] · [Once-bound soundness][bounded]

## Singleton coordinates for exact LambdaSSA regions

The contextual closure of the existing `WithPhaseUniformity` and
`WithBoundEntryEta` seeds supplies guarded unit η and is sound for `Valid`.
`pack_eq_iff` identifies its equations at arbitrary typed input contexts and
ordered exit lists with equality of packed singleton arrows. It binds every
branch argument once, including inside nested CFGs, then packs inputs as a
product and exits as a tagged sum. Under the same model assumptions,
`denoteFunctor_map_packedBoundArrow` gives native denotation in those
coordinates, and cancellation recovers equality at the original interface.
[Joined presentation][phase-bound] · [Denotation comparison][exact-pack]

The chosen guarded iterator supplies fixpoint, naturality, codiagonal and
strength. The opt-in `WithInstructionFreeUniformity` closes the joined
seeds under a typed inference rule. Its commuting premise is an equation
in the same native closure. `project_eq_iff` recovers that premise from
quotient equality, and `iterate_of_square` proves uniformity for arbitrary
quotient steps when the state map has an instruction-free return
representative. Those representatives may use projections, case and abort.
Their denotations are images of value maps in every model quantified by
`Valid`. The closure's `pack_eq_iff` still applies at every exact input and
ordered-exit interface. [Native closure][uniformity-defs] · [Quotient law][uniformity-law] · [Joined instance and soundness][uniformity-instance]

To obtain the existing `StructuralUniformity` field, the next obligation
is to give every central, copy- and discard-preserving arrow in this
quotient a representative covered by the rule. If the certified state-map
class needs to grow, each added map needs a value-functor witness in every
`Valid` model. The chosen graph coherence lemma covers determined typing.
Admission of the whole syntax model still requires unrestricted
`RegionTypingCoherent` and the locally small universe comparison, followed
by reflection at the packed interfaces. [Coverage criterion][uniformity-law] · [Chosen-model coherence][syntax-coherence]

```sh
lake build --wfail \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.EntryLet.Obstruction.Categorical.Validity.Thms \
  +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Thms \
  +Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Thms \
  +Silmaril.SSA.Isotope.LetIter.Categorical.Empty.Validity.Thms \
  +Silmaril.SSA.Isotope.LetIter.AbortSequence.Intrinsic.Model.Default.Thms
```

[ssa]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/EntryLet/Obstruction/Categorical/Validity/Thms.lean
[ssa-valid]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/Reflection/Defs.lean
[ssa-quot]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Category/Singleton/Thms.lean
[iter-defs]: ../../Silmaril/SSA/Isotope/LetIter/Categorical/Empty/Validity/Defs.lean
[iter]: ../../Silmaril/SSA/Isotope/LetIter/Categorical/Empty/Validity/Thms.lean
[iter-valid]: ../../Silmaril/SSA/Isotope/LetIter/Categorical/Syntactic/AbortSequence/Category/Model/LocallySmallValidity/Defs.lean
[iter-api]: ../../Silmaril/SSA/Isotope/LetIter/Categorical/Equations/Thms.lean
[iter-quot]: ../../Silmaril/SSA/Isotope/LetIter/AbortSequence/Intrinsic/Defs.lean
[iter-repaired]: ../../Silmaril/SSA/Isotope/LetIter/AbortSequence/Intrinsic/Model/Thms.lean
[iter-criterion]: ../../Silmaril/SSA/Isotope/LetIter/AbortSequence/Intrinsic/Model/Default/Thms.lean
[errata]: https://github.com/imbrem/thesis/blob/09a691746691c4871e45fa2dd601f5efa13f4556/papers/isotope/ERRORS.md#entry-let-sequencing-for-regions
[product]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithBoundEntryEta/Comparison/Thms.lean
[bounded]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithBoundEntryEta/Thms.lean
[phase-bound]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/Thms.lean
[exact-pack]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Extension/Singleton/ExactPacking/Thms.lean
[uniformity-defs]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Extension/Singleton/Uniformity/Defs.lean
[uniformity-law]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Extension/Singleton/Uniformity/Thms.lean
[uniformity-instance]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/WithAdministrativeReturns/WithGuardedTablePacking/WithPhaseUniformity/WithBoundEntryEta/WithInstructionFreeUniformity/Thms.lean
[syntax-coherence]: ../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Extension/Singleton/StructuralValues/Freyd/Iteration/Coherence/Thms.lean
