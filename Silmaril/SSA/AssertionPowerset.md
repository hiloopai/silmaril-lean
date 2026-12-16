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
