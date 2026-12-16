# Neel Krishnaswami’s commutative state monad over heaps

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) wrote
*A commutative state monad over heaps*, `notes/heap-monad.md` in *ssa-v2*,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`. The constructions and
Lean proofs here extend that work. The original heap, finite permutations,
support and restriction quotient remain those of the pinned development.
The [heap slice](../../../Silmaril/SSA/HeapSlice/Defs.lean) supplies the
objects, footprint-preserving equivariant maps and separating tensor.

## Computations on separate footprints

Import [`Silmaril.SSA.HeapLocal.Thms`](../../../Silmaril/SSA/HeapLocal/Thms.lean).
Names below are relative to `Silmaril.SSA.HeapLocal`. Atoms form an infinite
type with decidable equality. There are two concrete state spaces.
The default is the pinned heap of numbers and names. For §1.2 in full,
use `H := HeapSlice.ValueHeap A V` with **any nominal value type** `V`.
Freshness concerns the whole support, including support of stored values.

[`Store`](../../../Silmaril/SSA/HeapLocal/Store/Defs.lean) specifies how
domains and union interact with the nominal separation algebra. Both
instances are proved from the heap APIs. `joint_pinned` identifies
the tensor constructor with `HeapSlice.pair`. The two models share the
proofs below. Use `monadOver A H b`, `strongMonad A b H`,
`globalMonad A H`, `Realisation.functor A b H` and `completeElgot A H`.
[Public examples](../../../Silmaril/SSA/HeapLocal/Tests.lean) exercise
both representations.

| Source | API and meaning |
| --- | --- |
| §§3, 4.1 | `Out.bind_ok` computes strict substitution using **any** representative fresh for **any** finite support of the continuation. `Out.bind_smul`, `Out.bind_hide` and `Out.bind_assoc` justify changing representatives and nesting substitutions. |
| §4.1 | `domain_eq` and `success_iff` show that the public part of the output domain is independent of the representative and must lie in the input domain. `local_support` computes support of the heap and its restricted result together. |
| §4.2 | `T false X` is the total local family. `unit_extend`, `extend_unit` and `extend_comp` give the Kleisli laws. `triple` uses the library’s [Kleisli triple](../../../Silmaril/Semantics/Calco2019/KleisliTriple.lean) to construct `monad`. |
| §4.3 | `strength_natural`, `strength_unitor`, `strength_assoc`, `strength_unit` and `strength_extend` prove naturality and (S1)–(S4). `strongMonad` packages them in Krishnaswami’s `SSA.StrongMonad`. |
| §4.4 | `parallel_ok` gives both evaluation orders on mutually fresh representatives. `apart_runs` supplies such representatives outside any additional finite set. `commutative` and `symmetric` are equalities of morphisms. |
| §4.5 | `T true X` admits one `bottom X h` in each fibre. All the preceding laws hold in this mode too. `parallel_fail` proves strictness of both orders in both inputs. This completes the partial case left open in the note. |

[`KleisliTensor.monoidal` and `KleisliTensor.symmetric`](../../../Silmaril/SSA/HeapLocal/Kleisli/Thms.lean)
equip the Mathlib Kleisli category of either local monad with the
symmetric monoidal structure asserted in §4.4. Its tensor on arrows is
`ktensor`, the slice tensor map followed by `parallel`.
`ktensor_right_left` and `ktensor_left_right` identify both factorizations.
`ktensor_comp` gives interchange and `ktensor_assoc` gives naturality
of reassociation. Both proof-bearing structures can be installed locally
with `letI`.

The low-level `Out.bind` returns failure outside the finitely supported
fragment. Its evaluation and associativity theorems require support.
All local morphisms are equivariant, so their continuations meet this
requirement. The helper `attach` fails on overlaps. `fresh_sep` proves
the successful representatives used by strength never overlap.

## Global state and frames

[Global](../../../Silmaril/SSA/HeapLocal/Global/Defs.lean) implements §5.1
as finitely supported partial functions from heaps to restricted heap–value
pairs. A `StateK` continuation takes both a new heap and a returned value.
Support is joint in those two arguments. `StateK.ret_comp`, `comp_ret`,
`comp_assoc` and the corresponding `Global` laws prove substitution in
state-passing form.
[`globalMonad`](../../../Silmaril/SSA/HeapLocal/State/Thms.lean)
packages the operations into a categorical monad on `HeapSlice.NomSet`.
The action on global functions is conjugation. `StateK.curryEquiv`
identifies joint support with finite support of the function from values
to global computations. `realises_continuation` gives the substitution
law in this curried form.

* **§5.2.** [`frame_ok`](../../../Silmaril/SSA/HeapLocal/Frame/Defs.lean)
  evaluates using any binder fresh for the frame. `Realises` requires the
  same outcome for all frames. [`unframe`, `realises_unique`, `wp_iff`
  and `realises_realise`](../../../Silmaril/SSA/HeapLocal/Frame/Thms.lean)
  show that a global function local at a given heap determines exactly
  one outcome, and that every local computation has a global realiser.
* **§5.3.** [`seq_ok`, `separate` and `separate_total`](../../../Silmaril/SSA/HeapLocal/Sequence/Thms.lean)
  identify the two global orders on **all extensions** of the combined
  footprint. `framePair` explicitly projects the local separating pair to
  the ordinary result pair used by global state. Total inputs also give
  definedness.
* **§6.** `realises_pure` and `realises_extend` prove the relational
  unit and substitution laws. The global continuation must realise the
  local Kleisli arrow at each argument. With canonical realisers,
  `realise_bind` and `realiseK_comp` give equality everywhere.
  `realiseK_injective` shows no local arrow is lost. The canonical
  identity checks that the input heap extends the argument’s footprint.
  Global return accepts every heap. The unit claim therefore concerns
  realisation on the prescribed extensions.

[`Realisation.functor`](../../../Silmaril/SSA/HeapLocal/Realisation/Thms.lean)
gives a categorical formulation of §6. Its source is the Kleisli category
of either local monad. Its target is the Karoubi envelope of the global
Kleisli category. An object there is equipped with an idempotent arrow
which serves as its identity. Here that arrow checks the footprint,
as `checked_join` and `checked_outside` specify. `run_functor` identifies
the underlying maps with canonical realisation. The functor is faithful.
This construction makes composition and both identity laws exact. It
does not assert a monad morphism on a common base category.

## One-cell programs and comparison with ordinary state

* [`alloc`, `read`, `write`, `free`](../../../Silmaril/SSA/HeapLocal/Allocation/Thms.lean)
  have the §4.1 types using `HeapSlice.pts`. `allocGlobal_at` computes
  the §5.1 global allocator from the canonical realiser by projecting
  the returned address. It works for **every** address fresh for the heap
  and the stored value. `no_raw_allocator` proves the deterministic
  impossibility argument using a heap of zeros on a support of the
  purported allocator. `canonical_unit_ne` witnesses the global identity
  obstruction for every argument owning a nonempty heap.
* [`Value.alloc`, `Value.read`, `Value.write`, `Value.free` and
  `Value.allocGlobal_at`](../../../Silmaril/SSA/HeapLocal/Values/Thms.lean)
  use the arbitrary-value heap and `ValueHeap.points`. Only
  `Value.no_raw_allocator` and `Value.no_cartesian_strength` need
  a nonempty value type. In the former, a constant heap covers the
  support of both the function and a chosen stored value.
* [`Predicate.wp`](../../../Silmaril/SSA/HeapLocal/Predicate/Thms.lean)
  is the set-valued state precondition in §5.4. Results must be
  nonempty on every frame, and every result must preserve that frame.
  `wp_ret`, `wp_bind`, `wp_keep` and the equations for `ret`, `bind`
  and `keep` give the predicate-preserving strong monad laws.
  `wp_frame`, `wp_forward` and `wp_backward` prove the frame rule and
  both inclusions over the original `SSA.SepAlg.star`.
* [`Predicate.strongMonad`](../../../Silmaril/SSA/HeapLocal/Tracked/Thms.lean)
  packages these laws on ordinary sets with state predicates and
  predicate-preserving functions. Equality of arrows is equality on
  the whole carrier. [`leftOrder_eq`, `rightOrder_eq` and
  `noncommutative`](../../../Silmaril/SSA/HeapLocal/Comparison/Thms.lean)
  identify the two strength composites and distinguish them even when
  the tensor precondition holds.
* [`Predicate.probe_order`, `reuse` and `overwrite`](../../../Silmaril/SSA/HeapLocal/Contrast/Thms.lean)
  distinguish the global orders on actual heaps. `probe_wp`,
  `allocate_wp` and `release_wp` check the footprints in the two
  examples where the preconditions separate. A frame can be consulted
  without changing it. The allocator here returns all addresses outside
  the current domain as ordinary, publicly observable values.

## New results on the questions in §6

The **partial** local monad admits complete Elgot iteration.
[`completeElgot`, `completeElgot_total`, `completeElgot_iter`](../../../Silmaril/SSA/HeapLocal/Complete/Thms.lean)
use the library’s [CALCO 2019 interface](../../projects/logic/calco2019.md) for Levy
and Goncharov. Total guardedness means that **all loop bodies** are
admitted. The loop itself may diverge. The carrier and monad operations
are exactly `monad A true`.

* [`kc_hits`, `union_kc_left`, `union_kc_right`](../../../Silmaril/SSA/HeapLocal/Order/Thms.lean)
  describe successful substitution and its preservation of unions of
  graphs. The order is pointwise flat. A successful approximation never
  changes when more iterations are allowed.
* [`iter_hits`, `iter_fix`, `iter_least`, `iter_forever`](../../../Silmaril/SSA/HeapLocal/Iteration/Thms.lean)
  characterize the least solution. A success occurs at a finite stage.
  A loop without such a stage yields bottom, including an infinite
  succession of allocations. No common finite bound on running time is
  assumed.
* `iter_natural`, `iter_codiagonal` and `iter_uniform` give the Elgot
  equations. The library derives dinaturality. [`distribute` and
  `iter_strength`](../../../Silmaril/SSA/HeapLocal/Elgot/Thms.lean)
  prove compatibility with the separating tensor across both branches
  of the loop.
* [`no_cartesian_strength`](../../../Silmaril/SSA/HeapLocal/Cartesian/Thms.lean)
  rules out even a single component of Cartesian strength for the total
  monad. A cell and a computation freeing it share an input footprint,
  but the cell and the empty-footprint result cannot share an output
  footprint. `no_cartesian_projection` rules out preserving the second
  projection even for partial computations.
* [`PER.counterexample`](../../../Silmaril/SSA/HeapLocal/PER/Thms.lean)
  checks a precise reading of the tensor obstruction. Two pointwise
  equivalence relations, invariant under renaming, have a separating
  convolution which relates 0 to 1 and 1 to 2 on one cell, but never
  0 to 2. The two witnesses use different decompositions of that heap.
  This concerns pointwise transitivity and the existential split tensor.
  It makes no claim about other notions of transitivity or proposed
  repairs to the function space.

## Eilenberg–Moore algebras

New results on §6 apply to **both** local monads and both heap
representations. Use [`Algebra.Thms`](../../../Silmaril/SSA/HeapLocal/Algebra/Thms.lean).
The names in this section belong to `Silmaril.SSA.HeapLocal.Algebra`.

* `Alg A H b` is the Mathlib category of algebras for `monadOver A H b`.
  `free`, `forget` and `adjunction` are Mathlib’s constructions.
  `fold` extends a map from generators. `unit_fold` and `fold_unique`
  prove the two inverse equations.
* [`map_surj`](../../../Silmaril/SSA/HeapLocal/Quotient/Thms.lean)
  lifts a surjection through the local monad. A lift of the returned
  value has precisely the same footprint. The original restriction
  therefore gives a valid lift of the computation.
* [`Equations.quotient`](../../../Silmaril/SSA/HeapLocal/Coequalizer/Thms.lean)
  imposes any collection of same-footprint equations. Two values are
  identified exactly if they have the same footprint and every
  homomorphism solving the equations identifies them. The quotient
  stays in the original universe. The action descends because the
  monad preserves surjections and the action respects this intersection
  of kernels. `Equations.fac` and `ext` give its universal property.
  `coforkColimit` supplies **all coequalizers** of algebras. Equalizers
  lift from the slice. No accessibility assumption is needed.
* [`tensorAlg` and `bilinearEquiv`](../../../Silmaril/SSA/HeapLocal/Bilinear/Thms.lean)
  impose the two action equations on the free algebra on the separating
  tensor. Algebra maps out of the quotient correspond exactly to
  separating maps linear in each argument. `generators_bilinear`,
  `tensorDesc`, `tensor_fac` and `tensor_ext` give the introduction,
  elimination, computation and uniqueness rules.
* [`homAlg` and `closedEquiv`](../../../Silmaril/SSA/HeapLocal/LinearHom/Thms.lean)
  give the internal hom and currying. Its underlying family is the
  equalizer in the slice wand of evaluating a computation before or
  after acting on the argument. `sections_iff` identifies the test
  pointwise. `pull_interchange` uses commutativity to keep evaluation
  linear in the argument when the function itself is computed.
  `hom_unit` and `hom_assoc` prove the algebra laws.
* [`tensorAdjunction`](../../../Silmaril/SSA/HeapLocal/BiMaps/Thms.lean)
  exhibits `tensorWith Y ⊣ internalHom Y`. The left adjoint sends
  `X` to `tensorAlg X Y` and the right adjoint sends `Z` to
  `homAlg Y Z`. `both_comp`, `exchange_natural` and `exchange_twice`
  describe functoriality and the involutive swap.

### Coherence and the free functor

[`monoidal A H b`, `symmetric A H b` and `closed A H b`](../../../Silmaril/SSA/HeapLocal/Closed/Thms.lean)
give Mathlib’s symmetric monoidal closed structure. Install them
locally in that order. The unit `one A H b` is the free algebra on the
singleton over the empty heap. The symmetry exchanges the two
generators. Mathlib uses tensoring on the left for closure. Its
right adjoint is the same `internalHom`, by symmetry.

* [`Generates` and `box`](../../../Silmaril/SSA/HeapLocal/Generating/Thms.lean)
  describe families of generators indexed in the slice. Currying and
  exchange show how to test equality of maps on nested tensors.
* [`triple_curried`](../../../Silmaril/SSA/HeapLocal/ThreeInputs/Thms.lean)
  puts one argument in the internal hom and proves linearity in both
  remaining arguments. [`image_associate` and `image_unassociate`](../../../Silmaril/SSA/HeapLocal/Bracketing/Thms.lean)
  compute the associator and its inverse on generators. The
  [pentagon, triangle and both hexagons](../../../Silmaril/SSA/HeapLocal/Diagrams/Thms.lean)
  follow from those of the heap slice.
* [`freeTensor`](../../../Silmaril/SSA/HeapLocal/FreeTensor/Thms.lean)
  identifies the tensor of free algebras with the free algebra on the
  separating tensor. [`freeBraided`](../../../Silmaril/SSA/HeapLocal/FreeFunctor/Thms.lean)
  equips the free functor with the corresponding strong symmetric
  monoidal structure. `joinFree_parallel` and `joinFree_strength`
  identify the map on pairs of computations with §4.4 parallel
  composition and its specialization at a pure input with §4.3 strength.

### Value contexts and EEC†

For a slice family `U` and algebras `Y` and `Z`, `paramEquiv U Y Z`
identifies homomorphisms from `tensorAlg (Free b U) Y` to `Z` with
slice maps from `tensor U Y.A` to `Z.A` linear in the computation
input. The parameter may own a footprint disjoint from that input.
For pure parameters the [slice isomorphism](../../../Silmaril/SSA/HeapSlice/Parameters.lean)
`pureTensor` identifies this input with an ordinary pair carrying the
computation’s footprint. `no_cartesian_strength` and
`no_cartesian_projection` explain why one cannot extend this
interpretation to sharing arbitrary heap footprints via the slice product.

[HigherEEC](ssa-higher-eec.md#structural-values-and-separate-resources)
supplies the structural interpretation with ordinary sets as values.
Its construction uses `HasCoequalizers` to obtain all coproducts of
computation algebras. For the comparison, separately import
[`Silmaril.SSA.HeapLocal.Structural.Thms`](../../../Silmaril/SSA/HeapLocal/Structural/Thms.lean).
The names remain in `Silmaril.SSA.HeapLocal.Algebra`.

* [`values A H b B`](../../../Silmaril/SSA/HeapLocal/Copower/Defs.lean)
  is the free algebra on the discrete set `B` at the empty footprint.
  `valuesIso` identifies it with the coproduct of `B` copies of
  `one A H b`. The left adjoint `tensorWith P` preserves this coproduct.
  `copowerIso` and `powerIso` identify the corresponding Set-indexed
  coproduct and product of copies of **any** algebra with a tensor
  and a linear function space respectively. The domain `B` may be
  infinite or empty.
* For a fixed interface `X`, write `M = HigherEEC.Structural.heapBase X b`
  and `V = values A H b B`. `structuralCopower` gives
  `M.cop B P ≅ tensorAlg V P`. `structuralPower` gives
  `M.pow B P ≅ homAlg V P`. `structural_inn`, `structural_ev`,
  `structural_cocur` and `structural_cur` compute the four EEC
  operations under these isomorphisms.
* In the [partial EEC† model](../../../Silmaril/SSA/HigherEEC/HeapModel.lean)
  the second component is opposite. `feedbackCopower` and
  `feedbackPower` identify both components, exchanging tensor and
  internal hom on the second one. HigherEEC supplies the feedback
  operators and the total-mode obstruction `no_total_iter` for
  inhabited interfaces.

This comparison addresses Krishnaswami’s question in §6 about
*λ_iter, EEC with iteration, and the label calculus*,
`notes/lambda-iter-and-eec.md` at the same revision.
It restricts duplication to external values. The separate
[accessibility proof](ssa-heap-accessible.md) shows that both local
monads preserve small filtered colimits. The tensor construction
is independent of that proof.

## Background and checks

Krishnaswami credits Pitts, *Nominal Sets* (2013), O’Hearn and Pym on
bunched implications (1999), Day on convolution (1970), Calcagno, O’Hearn
and Yang on local action (2007), Kock on monads on symmetric monoidal
closed categories (1970), and Stark on local names (1996).
The partial case and the formal proofs here are new.

```sh
lake build --wfail +Silmaril.SSA.HeapLocal.Thms +Silmaril.SSA.HeapLocal.Tests
lake env leanchecker --fresh Silmaril.SSA.HeapLocal.Thms
lake env leanchecker --fresh Silmaril.SSA.HeapLocal.Structural.Thms
make check-source
```
