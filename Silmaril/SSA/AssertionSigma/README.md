# Observable answers in Neel Krishnaswami’s SSA v2

**Neel Krishnaswami** wrote *Answers in a dominance: a sketch*,
`notes/lab-sigma.md` §§1–8 in *SSA v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The note's SHA-256 is
`54400f31c7a9bae50efe8797f310f02dafac4c6c9aaaf1ca965c32ac57be5b78`.
See the [attribution and third-party notice](../../../NOTICES/KrishnaswamiSSA/README.md).
Krishnaswami cites Giuseppe Rosolini's *Continuity and effectiveness in topoi*
(1986) for dominances and credits Michael Smyth and Gordon Plotkin for the
connection between predicate transformers and powerdomains.

The note proves three facts and proposes several models. This extension
formalizes those facts, proves new representation and induction theorems,
and gives counterexamples to some broader readings of the proposals.
It leaves the [original port](../Krishnaswami/Thms.lean) unchanged.

## Start here

Import [`Silmaril.SSA.AssertionSigma.Thms`](Thms.lean).
Names below are relative to `Silmaril.SSA.AssertionSigma`. The more
specific headers can also be imported independently.

* To compare existing behaviours, specify the allowable tests `B` on
  exits and the entry precondition `P`. Use `refines_iff_hull` or
  `agrees_iff_hull` on relations `r s : X → Set Y`. The type `Y`
  can record a label, payload and final heap.
* To interpret λ_lab, use `model R` with an ω-complete partial order
  of answers `R` with bottom. An instruction returning an `X` acts on
  `X → R`. For heap tests `A`, take `R := Answer A`. Use `realize`
  for a relation that sends permitted postconditions to permitted
  preconditions. The root header supplies instances for all sets,
  topological opens, upper sets and extension-closed heap predicates.
* For a presheaf model, give a `Dominance C`. Use `D.lifting` for the
  monad of partial maps and `D.tests H` for the admissible observations
  of a presheaf `H`. `D.HasIteration` suffices for `ChainClosed (D.tests H)`.

## §§1, 4–6. Polarity and relative equations

[Order](Order/Thms.lean) works for *any* family `B` of observable
predicates. `may r Q` tests for some finite result in `Q`.
`liberal r Q` requires all finite results to lie in `Q`.
The latter includes inputs with no results. `liberal_dual` proves
the classical complement formula even for nondeterminism.
`may_graph` identifies may success with termination and liberal
correctness for a deterministic partial map. In general may success
does not imply success on all branches or absence of divergent paths.

* `may_bot` is empty. `liberal_bot` detects absence of results.
  `agrees_diverge` shows that the top continuation still distinguishes
  a finite result from divergence. Positive detection of nontermination
  and distinguishing a returning program are different questions.
* `hull B K` contains a point if every allowed test containing it
  intersects `K`. Refinement means inclusion in the other outcome
  hull. Equality means equality of hulls. `refines_iff_closed` reverses
  the order on complementary tests. This uses external classical
  complementation and does not require complements to be open.
* `agrees_iff_guard` and `refines_iff_guard` reduce relative
  comparison to guarded comparison. `Refines.suffix` requires an
  observable continuation. `Refines.prefix` requires the prefix to
  establish the precondition on every result. `diverge_le` and
  `prefix_le` give the least behaviour and the inequality for a
  prefix that only returns its input.

## §§2–4, 8. When does a transformer represent a behaviour?

| Ambient setting | Representation theorem |
| --- | --- |
| Arbitrary external tests | [`covers_iff_represents`](Representation/Thms.lean) gives a necessary and sufficient cover condition. `represents_kernel` constructs the maximal relation, removing points in rejected tests. When tests admit arbitrary unions, the condition is equivalent to preserving those unions, including the empty one. |
| All subsets | `powerset_representation` gives a unique relation. `powerset_partial_representation` gives a unique partial function when binary intersections are also preserved. Neither assumes preservation of top. `demonic_finite` characterizes liberal transformers preserving top, binary meets and nonempty directed unions by **finite** outcome sets. |
| Topological opens | `closed_representation` constructs closed outcome sets. Binary meets characterize preirreducibility. `quasiSober_iff_representation` proves existence of a generic point for every nonempty irreducible closed set is necessary and sufficient, even testing a single input. `partial_unique` uses T₀. `open_partial_representation` gives open inverse images, including an open domain, when the transformer returns opens. |
| Global presheaf observations | [`Dominance.kleisli_iff_extension`](Stages/Thms.lean) characterizes representation by the existence of a coherent extension to the stagewise powersets. [`Coherent`](Stages/Defs.lean) requires arbitrary unions, binary intersections, stability of success on direct images under restriction, and an open sieve of definedness. `stage_representation` gives uniqueness for a **specified extension**. No uniqueness from global tests alone is implied. |
| Internal presheaf observations | [`Dominance.internal_representation`](Internal/Thms.lean) gives a criterion on the actual map Σ^B ⟶ Σ^A and uniqueness of the Kleisli arrow A ⟶ L B when equality on B is observable. |

The presheaf construction works over any small category `C`.
[Dominance](Dominance/Defs.lean) is a pullback-stable family of open
sieves containing truth. Its local meet axiom tests the second sieve
only where the first holds. [`open_comp`](Dominance/Thms.lean) proves
closure of open partial graphs under composition.
[`liftEquiv`, `adjunction`, `lifting` and `liftingOne`](Lifting/Thms.lean)
construct the classifier, the monad and the natural isomorphism L1 ≅ Σ.
`classify_id` and `classify_kleisli` identify graph identity and composition
with monad unit and Kleisli composition.
[`answerEquiv`, `holds_comp` and `observable_guard`](Presheaf/Thms.lean)
connect maps to Σ, inverse images and guards. The truth-only dominance
on a nonempty site cannot supply falsity. Binary meets follow from
dominance, but bottom and increasing countable joins are additional
assumptions when using the iteration construction.

### Internal homomorphisms (§4.2 and §8 item 4)

[`D.power B`](Internal/Defs.lean) is Mathlib's presheaf exponential
`B.functorHom D.sigma`. The equivalence `D.contextual B U` interprets
a map from a parameter presheaf U into this exponential as an open test
on B × U. `Sat` evaluates it. `answerFunctor` sends a graph to its
inverse image `p.preimage` on the exponentials and reverses composition.

The homomorphism laws quantify over all contexts. For an index map
U ⟶ V, form the union of tests in each fibre whenever the result is
observable. `PreservesIndexedUnions` requires the transformer to commute
with these unions. This includes empty fibres. Under `D.OpenDiagonal B`,
[`indexedUnions_iff_kernel`](Internal/Thms.lean) identifies exactly the
transformers represented by a unique open relation. The relation is
obtained by applying the transformer to equality on B with one argument
as a parameter. Binary meets force this relation to be functional.
Applying the transformer to truth shows that the domain is open. The
proof needs neither preservation of truth nor a stagewise extension.

`preimage_order` then identifies refinement with graph inclusion.
`openDiagonal_all` covers every presheaf for the full dominance.
`openDiagonal_of_injective` also works for injective restrictions when
falsity is open. Necessity of the homomorphism laws (`preimage_laws`)
holds unconditionally. For the truth-only dominance there is just one
action on answers, even for two distinct total Boolean constants.

## §§2–3, 5–6, 8. What can a continuation tell apart?

* [`bool_local_inf`, `bool_dominance` and `equivariant_fibres`](Limits/Thms.lean)
  prove the two Boolean classifications of §2.2. The fibre theorem
  starts with the given Boolean truth object and works for any group action.
* [`refines_upper`](Settings/Thms.lean) compares outcomes by upward
  simulation. `agrees_upper_graph` separates partial functions on a
  poset. `atInfinity_counterexample` checks a limitation of §4.2.
  On the upper sets of the naturals, the test for nonemptiness preserves
  joins and binary meets but has **no representing partial point**.
* `supported_rename` fixes the observer's allowed names.
  `agrees_nominal` shows that quantifying over **all** finite supports
  permits every singleton. In a nominal poset with monotone permutation
  action, `mem_hull_supported_upper` allows precisely renaming outside
  the fixed support followed by extension. `hull_nominal_upper` shows
  the order alone matters if support varies freely.
* `agrees_enumerable` separates outcomes on primitive-recursively
  coded types, again by singletons. `enumerable_not_complemented` and
  `enumerable_not_countably_closed` use Mathlib's halting theorem.
  External countability gives no effective indexing of the tests.
* [Heap](Heap/Thms.lean) proves closure under arbitrary unions,
  intersections, intuitionistic implication, separating conjunction
  and wand for extension-closed predicates of Krishnaswami's
  `SSA.SepAlg`. Upward closure of exact emp is top.
  `pointsTo_open`, `no_closed_read`, `leak_refinement` and
  `leak_strict` use the existing finite heap. The positive leak
  inequality requires fresh space and monotonicity of the suffix on
  the tests under consideration. Even an unreturned cell is visible.

## §§4–5, 7. Errors and loops

[`tagged_wp`, `liberal_reified` and `framed_wp`](Heap/Thms.lean)
connect the two readings to `notes/lab-assertions-ideas.md` and the
[earlier powerset model](../AssertionPowerset.md) of
`notes/lab-assertions-powerset.md`. An error exit can record a reason
or a heap. With its postcondition false, the liberal test factors through
catastrophic collapse. `powerset_agrees` transports any framed equation
to restricted observations of the canonical representatives. Catastrophic
fault has already forgotten individual successes and error details.

[Iteration](Iteration/Thms.lean) uses Krishnaswami's
`lean/SSA/Dom/ContMonad.lean`, `Dom/Lfp.lean` and `Lab/Sound.lean`.
The continuous continuation monad supplies the full indexed Elgot laws.
`sound_lab` applies to the pinned λ_lab syntax and equations.
`iter_le` proves §7 induction, `iter_eval` commutes evaluation with
iteration and `loop_approx` computes the increasing join of finite unfoldings.
This model includes continuous transformers that need not be relational.

[Reachability](Reachability/Thms.lean) identifies the loop of relational
instructions with `SSA.TypeModel.Reach` from `lean/SSA/Model/RelMonad.lean`.
See `loop_realize`, `observable_runs`, `may_induct` and `liberal_invariant`.
The [relative completeness results](Rules/Thms.lean) use arbitrary
semantic predicates. `liberal_iff_invariant` supplies a closed invariant.
`may_iff_variant` supplies an open invariant and a rank given by the length of a shortest
successful run. The rank need not be expressible or computable. A self-loop
refutes termination by invariance alone. [`agreement_not_re`](Limits/Thms.lean)
reduces nonhalting to agreement with divergence for an explicit
primitive-recursive family of transition functions. It requires only
the always-true continuation.

## Scope and checks

The global order and the internal exponential give different tests for
representation. Both proofs use classical Lean. The interpretation of
λ_lab has discrete exit tags. The iteration theorem for answers
does not equip every such classifier with an internal Elgot structure.
The results do not build the effective topos, identify an unspecified
guarded lifting with a dominance, hide garbage by parametricity, or give
a syntactic completeness theorem for the proposed targets A–D.
[Checks](Checks.lean) includes a non-Boolean sieve on the ordinary
tree of stages and an example using the full dominance there.

```sh
lake build --wfail +Silmaril.SSA.AssertionSigma.Checks
```
