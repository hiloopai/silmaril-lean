# Neel Krishnaswami’s assertion powerset model

**Neel Krishnaswami** wrote *λ_lab with assertions: the calculus, powerset
version*, `notes/lab-assertions-powerset.md` in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The note’s SHA-256 is
`603629190d8b3ee940f5b1d15d467fbe4cd77757232f379365317e93ea108922`.
The model and proof proposals are his. This topic contributes new Lean proofs.
It leaves the [attributed port](../../NOTICES/KrishnaswamiSSA) unchanged.
The categorical and language interfaces are Krishnaswami’s. The powerset
operations are [Silmaril’s catastrophic semantics](../Semantics/Relational/UB/WP/Thms.lean),
built on Mathlib.

## Finite outcomes and faults

A behaviour takes an initial state to a set of pairs of exits and final states,
or a distinguished fault above all such sets. The empty set gives no returns.
There is no separate observation for infinite paths. A single reachable fault
discards all possible returns. All results below use partial correctness.

| Source | API in `Silmaril.SSA.AssertionPowerset` |
|---|---|
| §6.1, M1 | [`Beh`, `ret`, `seq`](AssertionPowerset/Defs.lean), [`contMonad`, `seq_mono`, `seq_iSup_left`, `seq_iSup_right`, `seq_bot_iff`](AssertionPowerset/Thms.lean) |
| §6.4, M2 | [`strongElgot`, `ext_seq`](AssertionPowerset/Strong/Thms.lean) instantiate Definition 1.8 of `notes/proofs.md`. [`iter_eq_dagger`, `dagger_le`, `dagger_fault`, `sound_lab`](AssertionPowerset/Iteration/Thms.lean) relate the indexed model to the same loop. |
| §§6.3, 6.5, M3–4 | [`Triple`, `Agree`, `Equal`](AssertionPowerset/Framed/Defs.lean), [`star_wand`, `agree_iff`, `triple_seq`, `agree_seq`, `equal_frame`, `equal_iff_tests`](AssertionPowerset/Framed/Thms.lean) |
| M5–6 | [`triple_dagger`, `equal_dagger`, `simulation`, `equal_simulation`, `simulation_needs_safety`](AssertionPowerset/Simulation/Thms.lean) |

The order admits all suprema. Bind preserves arbitrary suprema on the left
and nonempty ones on the right. In particular, sequencing with divergence
on the right diverges precisely where the first computation is safe.

## Frames and simulation

`SSA.SepAlg.Join h g w` means that the owned heap and the frame compose
to the whole heap. The triple quantifies over **every** frame and preserves
that very frame in every result. Agreement quantifies over all such extensions.
Refined equality also checks the triple on both sides. The extensionality
test uses ordinary demonic weakest preconditions on each whole heap
and complements of singletons as postconditions.

For M6 the two finite approximants agree after transport at every depth.
At depth zero this uses safety of the simulation on the invariant and
all its extensions. The step uses the commuting square and closure of
the first invariant. Taking suprema preserves the equation. The proof
permits nondeterministic simulations and heap changes. Observing divergence
as an additional outcome would change the argument. The counterexample
uses a self-loop and an everywhere-faulting simulation.

These modules give a semantic interpretation and validate the original
λ_lab equations. The extensionality lemma concerns already typed
behaviours. It supplies neither a primitive specification nor a derivation
of typing. No assumption of typing completeness enters these proofs.

## Check

```sh
make check CHECK_TARGETS="+Silmaril.SSA.AssertionPowerset.Strong.Thms +Silmaril.SSA.AssertionPowerset.Simulation.Thms"
```

## Concrete heaps and independence

The [finite partial map](AssertionPowerset/Heap/Defs.lean) allows arbitrary
location and value types. Krishnaswami’s nominal heap uses a particular
value language and name restriction. Here the actual address escapes in the
result, and the allocator chooses any location absent from the **domain**.
Neither stored values nor previous use reserve an address. The read ghost
has no operational effect. Missing cells fault. Allocation has no possible
result when the domain exhausts the address space. Infinitude alone suffices
for the fresh-address argument, so the results apply to countably infinite
locations.

| Source | API |
|---|---|
| §4.7, M7 | [`Heap.read_known`, `write_same`, `write_write`, `alloc_write`, `alloc_free`, `write_free`](AssertionPowerset/Heap/Thms.lean) |
| §6.2, I2–3, M7 | [`Heap.Op`](AssertionPowerset/Instructions/Defs.lean), [`Heap.op_valid`, `op_exact`, `op_commutes`, `alloc_free_dependent`](AssertionPowerset/Instructions/Thms.lean) |
| M8, exactness | [`exact_iff`, `exact_seq`, `noFree_seq`, `noAlloc_seq`, `exact_commutes`](AssertionPowerset/Exact/Thms.lean), [`Heap.grows_iff`, `temporary_returns`, `temporary_not_exact`](AssertionPowerset/Instructions/Thms.lean) |
| M8, regions | [`Region`](AssertionPowerset/Independence/Defs.lean), [`commutes_iff`, `regions_commute`, `exact_regions_commute`](AssertionPowerset/Independence/Thms.lean) |

`alloc_free` discards the address. In `temporary` it escapes. Both restore
the heap, but the second returns fewer addresses in a larger heap. Exact
sequencing is justified when the first computation cannot grow the domain
or the second cannot shrink it. Then the intermediate heap fits the frame.

Region independence needs no exactness of the composite. Its proof moves
one primitive through a whole region and then moves the second region
through the first. It handles invariant-based loops by finite approximants.
At depth zero the other region must be safe. The test with an arbitrary
common continuation is equivalent to comparing the two orders with the
pair of results in the same order. In the exactness corollary the
allocation/deallocation restrictions are **between** regions. Either
region may itself allocate and free if the other preserves its domain.
`Region` describes compositional derivations at a fixed environment.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.AssertionPowerset.Instructions.Thms +Silmaril.SSA.AssertionPowerset.Independence.Thms"
```

## Derivability on λ_lab terms

[Refinement](AssertionPowerset/Refinement/Defs.lean) uses Krishnaswami’s
`SSA.LTm` and `SSA.Interp.interpL` directly. Assertions are predicates,
including logical parameters of arbitrary small types. A label refinement
is a predicate on its environment, tagged argument and heap. Subtyping is
reverse inclusion at fixed erasure. A region has a single dummy input.

`Spec.Der` is an inductive typing calculus specialized at one environment
and input. `Spec.Typed` quantifies over them. A pure branch is checked at
the value it actually receives. The other injection has false precondition.
In `op` a ghost and frame are fixed **before** the universally quantified
result. A heap-indexed cover packages existential elimination with
consequence. In `fix` a single family of invariants checks every back edge.

This is the full predicate meta-logic of §1.3 with valid entailment.
It allows heap ghosts, arbitrary predicates and pointwise derivations.
No theorem here asserts finitary normalization in a weaker first-order
language or decidability of an entailment.

| Source | API |
|---|---|
| S1, §6.4 | [`Spec.run_eq_erased`, `restore_forget`, `forget_restore`](AssertionPowerset/Erasure/Thms.lean). Erased typing is intrinsic. |
| S2–4 | [`typed_ren`, `typed_subst`, `typed_ssubst_iff`](AssertionPowerset/Refinement/Thms.lean) |
| S5–6 | `frame_free`, `remove_frame`, `need_der`, `der_iff`, `op_inversion` |
| S7–8, typing | `typed_eq` transfers typing in both directions through **every** original `SSA.LEqv` equation. |
| T1, M8 | `typed_sound`, `der_region`, `typed_commute` on actual intrinsically typed terms. |

The [predicate transformer](AssertionPowerset/Requirement/Defs.lean)
calculates the largest **derivable** precondition from contracts, without
using the primitive implementations. Its loop is a greatest fixed point.
[`Req.indexed`](AssertionPowerset/Requirement/Thms.lean) validates the
original theory, including uniformity by direct and inverse image of
invariants. Pairing the two indexed interpretations allows the same
substitution and soundness results to govern both execution and derivability.
The erasure theorem identifies the execution projection with the original
interpreter on all environments. In particular, changing a specification
does not change a run.

The inversion theorem gives one existential clause with a ghost and a
singleton frame. All continuations admitted by the specification must be
typable with that frame. Stoup expansion takes the largest derivable
precondition of the substituted blocks as its intermediate type.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.AssertionPowerset.Erasure.Thms"
```

## Equation derivations

[`Spec.Plain` and `Step`](AssertionPowerset/Specialization/Defs.lean)
record single unconditional λ_lab rules and specialization at immutable
values. `Plain` uses the original schemas of Neel Krishnaswami,
`lean/SSA/Lab/Eqv.lean`, at the revision above.
[`EqDer`](AssertionPowerset/Equations/Defs.lean) retains the actual
syntax at each input. It has structural rules, congruence for operations,
stoup sequencing and loops, and effectful simulation with a derivable
square. Equality of pure values uses the fixed interpretation. In
particular, pure control can be specialized and reassembled on either
side. Signature equations use a footprint and require both typings.
This explicitly allows the framed instance of a signature axiom at a
leaf. The `ext` switch separately enables the rule proposed in §5.4.

| Source | API |
|---|---|
| S2–5 | [`proves_ren`, `proves_subst`, `proves_ssubst`](AssertionPowerset/Equations/Thms.lean), [`eq_union`, `eq_frame_free`, `eq_remove_frame`](AssertionPowerset/Structural/Thms.lean) |
| §4.5, S7–8 | [`proves_rewrite`, `lift_lab`, `proves_lab`](AssertionPowerset/Lifting/Thms.lean) |
| S9 | [`Limits.sim_not_conservative`, `rewrite_not_conservative`](AssertionPowerset/Limits/Thms.lean) |
| T2–3 | `eqder_typed`, `eqder_sound`, `fix_sim`, `proves_sound`, together with `equal_seq`, `equal_frame` and `equal_dagger` |
| C4 | `proves_test_iff`, `complete_iff_typing`, `Limits.missing_contract` |

The lifting proof inducts on the original derivation, constructs the
required intermediate typings, and derives conditional uniformity by
simulation. It needs neither extra schemas nor extensionality. Conversely,
with trivial specifications, simulation equates a self-loop to an
effect followed by the self-loop. An erased interpretation in which the
effect faults separates the terms. Even without simulation, a fixed
data oracle can equate two constants that another interpretation separates.
This latter example uses only pure specialization. It does not address
conservativity for a restricted logic that cannot distinguish the fixed
data interpretation.

**Correction to C4.** The extensional tests use every heap in
`P ∗ ⊤` and both endpoints need derivable typings. Completeness for
all valid equations is then equivalent to completeness of typing.
Validity of the declared contracts alone does not suffice. The checked
counterexample implements a heap-preserving return with empty specified
precondition. Its reflexive equation is valid everywhere but no derivation
can use the operation at the empty heap. This remains true with the
entire predicate language available.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.AssertionPowerset.Limits.Thms"
```

## Relative completeness with the actual four heap rules

[**`HeapTheory.complete_with_heap_rules`**](AssertionPowerset/HeapRules/Thms.lean)
proves C4 for the full λ_lab syntax over the four fixed heap operations
with infinite locations, arbitrary data and arbitrary pure instructions.
It uses no primitive validity or completeness premise. It does use the
full meta-logic and the optional extensionality rule. It does not give
an effective decision procedure or completeness using §4 alone.

[The primitive criterion](AssertionPowerset/Completeness/Thms.lean)
asks whether every demonic postcondition true of an operation on a
bare heap is covered by some ghost and local frame of its contract.
`raw_subset_need` proves this property for every term by induction.
For a loop, the raw liberal precondition is an inductive invariant,
so the greatest derivable invariant contains it. `need_eq_wp` identifies
the calculated requirement with the framed weakest precondition.
`typing_complete` and `relative_complete` give the general result.

[`HeapTheory.Data.spec`](AssertionPowerset/HeapTheory/Defs.lean)
uses the source contracts. [`valid` and `precise`](AssertionPowerset/HeapTheory/Thms.lean)
discharge the criterion by splitting off the accessed cell, or by taking
the whole heap as the frame when allocating. The read ghost records the
initial contents. The [syntactic schemas](AssertionPowerset/HeapRules/Defs.lean)
expose a head operation and its continuation up to pure specialization
and plain λ_lab equations. `models` checks every schema, `law_typing`
transfers either typing to the other side, and `derive_law` proves each
instance **with extensionality and structural framing disabled**.
`regions` proves commutation on separate preconditions using just the
primitive kinds occurring in the two terms.

**Scope of S7.** Either typing suffices for all six heap equations and
the permitted heap exchanges. For abstract operations the situation is
different. [`OrderExample.exchange_typing_fails`](AssertionPowerset/OrderExample/Thms.lean)
uses valid empty-footprint specifications. Both orders always return
`(0, 0)` and preserve the heap. The first contract permits any number.
The second permits zero or the successor of a ghost chosen before the
operation. To establish that the second result is zero or the successor
of the first, one order can set the ghost to the first result. After
exchange it cannot. Thus even separate footprints and unconditional
commutation of implementations cannot transfer typing in general.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.AssertionPowerset.HeapRules.Thms +Silmaril.SSA.AssertionPowerset.OrderExample.Thms"
```

## Derived equations and optional ghost operations

[The opening examples](AssertionPowerset/HeapDerived/Thms.lean) are
`load_typed` and `load_eq`. `load_not_plain` separates the second
equation in the unrefined theory on the empty heap. These proofs use
the original pure terms, contexts, substitutions and stoup.

| Source | API |
|---|---|
| E3–5, §§3.4 and 4.8 | [`star_emp`, `star_comm`, `star_union`, `sub_meet`, `branch_left`, `dead_block`, `label_ext`, `commute_equal`](AssertionPowerset/Derived/Thms.lean), `SSA.Interp.sound_val`, `Ghost.cell_unique` |
| §4.8 | [`dead_read`, `after_read`, `after_write_same`, `across`](AssertionPowerset/HeapDerived/Thms.lean) derive rules without extensionality. The three `Known` constructors cover the postconditions of read, write and allocation. |
| §5.3 | [`Ghost.relate_eq`, `guard_eq_iff`, `assume_seq`, `possible_iff`, `possible_frame`, `assume_valid`, `assume_cannot_acquire`, `check_eq_ret`, `inhale_valid`, `inhale_exact`, `inhale_agree_iff`](AssertionPowerset/Ghost/Thms.lean) |
| §§5.3, 8 | `bare_equality_unsound`, [`assume_write_dependent`, `inhale_loses_identity`](AssertionPowerset/GhostExamples/Thms.lean) |

The [optional operations](AssertionPowerset/Ghost/Defs.lean) are
behaviours. They do not add constructors to the erased syntax.
Choosing a target followed by a relational guard realizes the exact
state-preserving relation. Testing for an owned part can inspect the
frame and therefore cannot transfer ownership. The faulting alternative
is exact and indistinguishable from return wherever it is typed.
The diamond modality expresses satisfiability in some extension.
With an already owned cell, it identifies that cell’s value.

Inhaling a heap instead adds compatible owned state. For at most one
possible heap, equality after inhalation reflects agreement on the
precondition. For an unspecified bit, the two programs in the example
read it, reset it, then return the bit or its negation. They disagree
on each small input, yet their sets of outcomes after inhalation agree
under every frame.

The region-exchange result is **semantic** with both typings and a
common continuation. Its derivation for arbitrary loops from the
instruction rules alone, without adopting the extra rule or using
extensionality, is a separate question in §4.8. The syntactic results
in this topic use full predicates and specialization. C0–C3,
nominal allocation, total correctness and other answer domains are
separate developments.

To check the entire topic together, use these four roots.

```sh
M=Silmaril.SSA.AssertionPowerset
make check CHECK_TARGETS="+$M.Strong.Thms +$M.GhostExamples.Thms +$M.HeapDerived.Thms +$M.OrderExample.Thms"
for root in Strong GhostExamples HeapDerived OrderExample; do
  lake env leanchecker --fresh "$M.$root.Thms"
done
```
