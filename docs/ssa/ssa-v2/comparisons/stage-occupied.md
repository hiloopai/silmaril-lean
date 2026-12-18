# Matching moves after feedback collection

An occupied rest can keep making marked moves while the visible round
has no worker. A change of the lower observer's heap need not prevent
a match. With a private table for the resumed work, we can also transfer
an infinite marked suffix without imposing a syntactic bound on that work.

[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md) develops
the stage argument in *ssa-v2*, `notes/concurrent/refinement.md` §4.15
at `b8884ccbb1015da71537e83bd9d5c1c0ff11c642`. This optional topic
extends his [split transitions](../krishnaswami-split-transitions.md)
at `f590ad4c25f3d06f230ba6003979ce238038d957`. It uses his thread
proofs, nominal separation algebra, heap law and simulation of resume
by merge. The new proofs, restrictions and examples are independent
Silmaril work. The proof of `frameSplit` adapts Krishnaswami's
[`fwdHeapInv`](../../../../Silmaril/SSA/KrishnaswamiForwardHeap/Thread/PoolLazyFwdHeapInv/Thms.lean).
The proof of `quietEdge` adapts his
[`fee_after_keep`](../../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Thread/PoolLazyFwdEnvERestC/Thms.lean).
The launch and segment arguments build on [StageForward](stage-forward.md).

## A changed heap

[`feeAfterQuietOk`](../../../../Silmaril/SSA/StageOccupied/Quiet/Thms.lean)
inhabits Krishnaswami's exact
[`FeeAfterQuietOk`](../../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Thread/PoolLazyFwdEnvERest/Defs.lean).
It is the lower-environment case with an occupied real rest, a quiet
label and a changed liberal product. Quiet describes the label. Either
value of the Boolean mark is allowed.

`quietEdge` returns one actual lazy move with that same mark and a
strong split endpoint. The renaming agrees on all real reserved names.
The bindings, ghost, lazy round, rest pool, private names, parked part
and product tokens stay fixed. The heap need not stay fixed. The lemma
also works if the product happens to stay fixed. The lower transition,
unchanged liberal free and private sets, source and target fits,
freshness, strong source pair and `FwdHyp` still matter.

Remove the lower observer from the two products.
[`frameSplit`](../../../../Silmaril/SSA/StageOccupied/Frame/Thms.lean)
compares the remaining heaps, including the visible workers and the
table. The binding permutation fixes the *owned* names of the lazy
rest frame. The backward hypothesis's value-swap law then gives
[a new lazy product](../../../../Silmaril/SSA/StageOccupied/Reheap/Thms.lean)
using the real post-move fit. The old lazy fit supplies the token facts.

### What is preserved from S4?

Krishnaswami's [exclusion predicate](../../../../Silmaril/SSA/KrishnaswamiForwardNames/StandIns/PoolLazyS4Inv/Defs.lean)
quantifies over every initial product of owned slots and every raw
chain of takes. No final token may name a free lock copy outside the
private set. When the new heap admits such a chain, the old fit
and the inclusion of the old liberal heap in the shown heap supply
a compatible starting heap for replay. Each join, destroy or acquire
removes exactly the corresponding table contribution. Acquire leaves
a held entry with empty part. [Replay](../../../../Silmaril/SSA/StageOccupied/Take/Thms.lean)
keeps the tables and all token components. This proves
[`noExp_heap`](../../../../Silmaril/SSA/StageOccupied/Exclusion/Thms.lean)
and the implication for the chosen quiet endpoint in `quietEdge`.
It covers the stage clause `i4k` even with a nonempty visible table.

## The nine kinds of rest-thread move

[`restMove`](../../../../Silmaril/SSA/StageOccupied/Family/Thms.lean)
uses Krishnaswami's established quiet, fork, newlock, stop and detach
cases. For acquire, release and destroy the renamed key must have
no lock entry in the visible lazy round. For join the corresponding
thread entry must be absent. Other keys can remain shared.
[Table comparison](../../../../Silmaril/SSA/StageOccupied/Table/Thms.lean)
then finds the private entry and proves the binding permutation fixes
the key. Krishnaswami's private cases apply. The label cannot satisfy
`TakesOut`, even with unmade liberal names. The theorem retains stop
privacy, an empty target rest outbox and continued occupation.
An occupied source has no pending round result, so collection there
is impossible. The empty-rest theorem from [StageEntry](stage-entry.md)
handles first collection.

## When the guards follow through a whole run

The [definitions](../../../../Silmaril/SSA/StageOccupied/Defs.lean)
give structural restrictions. Compare the two payload exclusions,
copy preservation and stop privacy in
[`FwdMoveOk`](../../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyFwd/Defs.lean).

- The lower environment issues no node labels. It may issue quiet
  or collection labels. The old pool has no active thread and the
  liberal free set is empty.
- The visible lazy table and the visible run-token map are empty.
  Every run token in the rest has a private key. This includes a
  detached worker whose table entry has been removed.
- For a round still running, `NoCreate` excludes fork and newlock
  throughout the visible trees, including every possible return
  of a primitive action. The restriction allows infinite trees.

[Preservation](../../../../Silmaril/SSA/StageOccupied/Round/Thms.lean)
covers visible steps and arbitrary lazy moves, including late binding,
collection and unmarked tails. The visible round supplies no run
token on collection. New rest tokens can arise in its own table,
where the allocation adds the new key to the private set.
There can be no free non-private copy with a held counterpart in
an empty table. Thus copy preservation and stage exclusion follow
at every weak partner with that table. The empty free set gives
both payload exclusions. Stop privacy follows from the token map,
including the case with no table entry. An old-thread step needs a
live worker, and a lower node is ruled out by the observer condition.

[Guarded responses](../../../../Silmaril/SSA/StageOccupied/Response/Thms.lean)
use a strong split pair with those structural facts. They retain the
result, occupancy, outbox and safe-action conditions from StageForward.
No transfer of infinite runs is assumed.

## Two transfer results

1. [After retirement](../../../../Silmaril/SSA/StageOccupied/Suffix/Thms.lean),
   start at an occupied strong pair with `Local` and an empty real
   round pool. Assume the forward hypothesis, the lower observer
   restriction, merge relation, validity and activity of the merged
   principal, and an ungated real infinite marked suffix. The strict
   lazy gate admits such a suffix from **either** flag. Neither the
   original continuation nor the resumed workers need `NoCreate`.
   There is no round step or further collection to authorize.
   Merge and activity force occupation and an empty rest outbox on
   the suffixes used in the proof. This theorem starts at a given
   pair. It makes no claim that arbitrary collection reaches it.
2. [At singleton entry](../../../../Silmaril/SSA/StageOccupied/Launch/Thms.lean),
   use a nil table, no principal run token, no active old worker
   or unmade liberal name, and the stated lower observer restriction.
   A single positive launch needs `NoCreate` only on that mapped
   batch. For `active_batches`, every original body input satisfies
   `NoCreate`. Closure under binding and finite rounds supplies all
   positive launches. The theorem retains `UnifHypR`, body comparison,
   support, invariant membership, `FwdHyp`, a confined public start,
   original fit, original infinitely many marks and activity. It gives
   public ungated batch validity and gated infinitely many marks for
   every width above some positive threshold.

The second theorem uses [positive batching](stage-batch.md) and
[gate transfer](stage-prefix.md). An initial **move** may mark.
Feedback collection still requires an earlier mark at the strict
gate. Exit collection does not. Neither result proves
[`S4KeepOk`](../../../../Silmaril/SSA/KrishnaswamiSplitTransitions/Thread/PoolLazyS4Inv/Defs.lean),
which requires the opaque readings of all rounds and preservation
at every qualifying partner. Shared takes, releases that require
publication or binding, old-thread moves and lower nodes with an
occupied rest remain outside the general move result. No general
`LinkOk` or uniformity theorem follows.

## Clients and replay

The [standard heap model](../../../../tests/ssa/stage-occupied/Heap.lean)
has a returning feedback body and a lower observer that cannot collect.
The initial mark, return and collection are separate transitions.
The [occupied pair](../../../../tests/ssa/stage-occupied/Reach.lean)
is reached at the strict gate. The [productive path](../../../../tests/ssa/stage-occupied/Matched.lean)
uses alternating distinct heaps, and [both transfer theorems](../../../../tests/ssa/stage-occupied/Witness.lean)
apply to this model. In `both_flags`, the reachable partner supplies
the local conditions by preservation. Resume and merge supply the
related full state along the original path. Validity and activity
persist there. A further marked real self-loop supplies the suffix.
Only the open flag is claimed reachable at this point. Restarting
at the other flag tests the suffix conclusion, without authorizing
the earlier feedback collection from a shut gate. The resumed
principal is silently divergent. This example does not run all
nine worker operations.
The [lock control](../../../../tests/ssa/stage-occupied/Controls.lean)
replays a nonempty raw chain with a disjoint heap and rules out the
same destroy with an overlapping heap. It also rejects a visible
target and a newlock tree for the corresponding restrictions.

```lean
module
import Silmaril.SSA.StageOccupied.Thms

open SSA.Pool.StageOccupied
#check feeAfterQuietOk
#check restMove
#check fragment_reach
#check active_batches
#check suffix
```

On a checkout with the prepared dependencies, compile the library
and replay its declarations with the pinned Lean checker.

```sh
lake build --wfail +Silmaril.SSA.StageOccupied.Thms
lake env leanchecker --fresh Silmaril.SSA.StageOccupied.Thms
```
