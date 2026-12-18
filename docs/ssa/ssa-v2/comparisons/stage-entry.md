# Which forward moves can be matched before collection?

[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md) develops
the stage argument in *ssa-v2*, `notes/concurrent/refinement.md` §4.15
at `b8884ccb`. His [split transition theorems](../krishnaswami-split-transitions.md)
at `f590ad4c` supply the pool step, collection and several observer cases.
This optional Silmaril extension proves the remaining observer case with
an empty rest, constructs split S4 at entry and checks preservation while
the real round remains at its body. These proofs and clients are independent
additions. The old-thread proof adapts Krishnaswami’s
[`feo_start`](../../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Thread/PoolLazyFwdEnvOldB/Thms.lean).

```lean
module
import Silmaril.SSA.StageForward.Entry.Thms

open SSA.Pool.StageForward.Entry
#check move
#check observer
#check preserved
#check stage
#check batches
```

## Two different domains

[The move theorem](../../../../Silmaril/SSA/StageForward/Entry/Move/Thms.lean)
uses the general result types, reading map, continuation and marking
predicate of the [split relation](../../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyFwd/Defs.lean).
Its source has a strong split pair and an empty real rest pool.
The round can already have run, and may have a pending result.
The theorem needs `FwdHyp`, the actual observer and table transitions,
the fits and freshness. It retains both payload exclusions, the predicate
on pending results, and the empty round outbox condition if the target
rest is occupied. Copy preservation follows from the start phase.
There is no rest thread that could stop. The empty rest outbox follows
from the source relation and the move cases.

The conclusion is the original `FwdMoveTo`, including a first lazy move
with the same Boolean, a finite unmarked tail, agreement on known images
and a strong endpoint. Collection works for either result kind under the
stated guards. The theorem uses the ungated systems. The [gate](stage-prefix.md)
still distinguishes feedback requiring an earlier mark from exit collection.

[The singleton theorems](../../../../Silmaril/SSA/StageForward/Entry/Observer/Thms.lean)
apply before a round-pool step. Here `StageOk` supplies the original body,
a supported invariant input and a support for the public singleton disjoint
from the unmade liberal stand-ins. The real rest is the empty configuration.
The original tree itself need not avoid those names.

- `guards` proves copy preservation and the exclusion for given names
  from the shared table. A rest step or a collection is impossible at
  this source. The round has no pending result.
- `observer` takes any real system move, `FwdHyp` and a strong pair.
  It proves `FwdMoveTo`, keeps the rest empty and recovers `StageOk`
  at the new reservation and table. It uses the names-post invariant.
  The liberal marking predicate is false, but the lower observer can
  still mark the first move. The conclusion allows iteration.
- `preserved` proves S4 at **every** weak split partner of that real
  destination for the [stage reading](stage-link.md), given `UnifHypR`
  and permanent support for the invariant. It does not require a
  particular chosen lazy path or a prior S4 proof.

## A stand-in consumed by an old thread

Krishnaswami’s unchanged-free-set proof can replay an old-thread move
with all unmade stand-ins erased. A raw allocation may consume a name
already in the reservation. Erasing it first changes the visible set of
allocations. The [allocation lemmas](../../../../Silmaril/Proofs/SSA/StageForward/Entry/Allocation.lean)
bound the learned names using the fact that every free stand-in has
already been seen. A shrinking free set forces a quiet outward label.
The real step may change the old pool and the visible heap.

The [new proof](../../../../Silmaril/Proofs/SSA/StageForward/Entry/Consume.lean)
keeps the stand-ins for the actual lazy move. It
[reconstructs the start condition](../../../../Silmaril/Proofs/SSA/StageForward/Entry/Shadow.lean)
with the remaining free set erased at the endpoint. Newly private old
names come from visible fresh allocations or the old free set. The split
key exclusion keeps the latter away from round thread IDs. Exclusion at
each slot keeps them out of the tokens of the whole product, including
run tokens. This argument concerns an empty rest only.

## Split S4

[`initial`](../../../../Silmaril/SSA/StageForward/Entry/Singleton/Thms.lean)
constructs one coloured round and its opaque reading. The nested liberal
observer starts with no old threads. The public support supplies the
no-giving clauses, including the run token, and rules out hidden names
in the parts of the initial table. The construction uses `UnifHypR`,
support of the invariant, a named observer, the support inclusions,
a supported invariant input, a confined public start and a fit.
It needs no refinement, tightness, infinite run, general move theorem
or invariant preservation premise.

`stage` recovers S4 for any weak partner of the known singleton or of
a single step from it that leaves a pending result. In the latter case
the opaque reading stays at the source, exactly as allowed by the head
clause of [S4](../../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Thread/PoolLazyS4Inv/Defs.lean).
[`batches`](../../../../Silmaril/SSA/StageForward/Entry/Batch/Thms.lean)
initializes S4 for both bodies batched at any positive width, retaining
the original resumption relation.

## Checks and limits

The [heap allocation client](../../../../tests/ssa/stage-forward/Entry/Allocation.lean)
reserves 0, 1 and 2. The round runs at 0. Old thread 1 allocates
stand-in 2, so the visible allocation set is empty. A strong response
and S4 hold. Erasing the free set at both ends makes that old-thread
transition with empty visible allocations impossible for **any** learned
set. A separate marked quiet self-loop is possible immediately at the
same source.

The [stage clients](../../../../tests/ssa/stage-forward/Entry/Client.lean)
initialize S4 at every positive width for a live principal and for an
observer waiting for an exit. They check a matched pending return with
S4 and the subsequent unmarked exit collection with a strong endpoint.
The rest is then occupied. The [delayed trace](stage-forward.md) leaves
the guarded domain on the subsequent rest return.

General guard derivation after round steps, S4 preservation through
arbitrary steps or collection, occupied-rest moves and full uniformity
remain open here. These results do not discharge the universal
`Moves` or `S4KeepOk` premises of `loop_inf_of_split`.

[The occupied-rest extension](stage-occupied.md) matches changes
of the lower observer's heap and transfers active marked suffixes
when the visible round has retired and the resumed work uses a private table.
