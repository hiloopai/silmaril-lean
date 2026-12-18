# When the first mark needs a returned value

Two identical loops can admit infinitely many external marks while **no**
batch of their rounds admits even one mark beside the lazy observer.
The [StageReader theorem][reader] assumes a successful lazy batch at
each required boundary. This page explains why body equivalence alone
cannot supply that premise.

This is an independent Silmaril result using [Neel Krishnaswami's][notice]
standard SC heap and observer rules from *ssa-v2*. The [stage guide][link]
describes his proposal in `notes/concurrent/refinement.md` §4.15 (e)–(h),
revision `b8884ccbb1015da71537e83bd9d5c1c0ff11c642`.

## Try one width

```lean
module
import Silmaril.SSA.StageDemand.Heap.Thms

open SSA.Pool.StageDemand.Example

example : Original body 1 ∧ ¬ Public 1 :=
  ⟨original_inf 1 (by decide), public_not_inf 1⟩

#check not_progress_of_equiv
```

The two batches run the same tree with different observers.
The [example][heap] reserves only the root ID 0. The input is 0,
the table and part are empty, and there is no run token.
The body always exits with numeric zero. The [client][client] checks
that the observer and its initial liberal state are exactly the ones
in the [StageBatch demand example][demand].

| System | What can mark? |
| --- | --- |
| External loop | Collecting the result marks once and enables marked quiet moves forever. |
| Original batch with resumption | Every positive width works. The gate permits an exit. All positive batches return the same exit, so [eventual success][batch] gives success at each positive width. |
| Public lazy batch | No first mark is reachable, even with the gate open. The obstruction also holds at width zero. |

## Which implication fails?

[`not_progress_of_equiv`][result] negates a universal rule for bodies
on this fixed heap and observer. Use the same body on both sides,
the identity map, a universal initial invariant and its name-indexed
extension. Supply the other `loop_inf` hypotheses, `KeepsNames`,
`EquivRet` at **every** reservation, input and part, the initial
`Next` and marked runs of **all** positive original batches.
The proposed conclusion is [`BatchProgress`][progress].
The constant exit satisfies every premise. Its initial boundary
already violates the conclusion. A rule for arbitrary pairs using
one-way body refinement alone would also have to cover this case.

This rule is Silmaril's own test. Krishnaswami's [`FwdRunOk`][forward]
at `f590ad4c` requires additional transition and chain hypotheses.
Its move clause requires the rest outbox to be empty afterward and
a nonempty live rest pool to remain nonempty. A return that fills
that outbox falls outside the clause. The counterexample leaves the guarded comparison, the
reported `StageFwdInfOk` and unrestricted loop uniformity undecided.
Both external loops in the example satisfy the conclusion of `loop_inf`.

[StageObservers](stage-observers.md) proves external marked transfer
for waiting observers and reduces the remaining test to observers that
never collect results.

## Test another observer

Choose a set of observer states closed under swaps. Show that the
auxiliary marking is false there and that each move without a result
collection stays in the set and is unmarked. This is
[`WaitsForResult`][wait]. Unmarked motion inside the set is allowed.

In the [lazy layer][rest] at `e2a996fe`, `LRel NoRes` excludes a direct
collection label. [`BsEnv.take`][take] would remove a present result,
but the observer clause requires the rest pool to remain unchanged.
Late bindings act on the observer by swaps. [`no_mark`][generic] excludes a marked
move after **any** finite path, for arbitrary round pools and readers.
It makes no claim that the pool is stuck. Apply
[`not_batchProgress`][boundary] at one reachable `Next` with a
waiting liberal observer and the required reservation, support and
invariant membership.

Run the [scoped build, clients, axiom and ownership audit, and fresh replay][check]
from the repository root.

```sh
bash tests/ssa/stage-demand/check.sh
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[reader]: stage-reader.md#when-the-first-mark-needs-an-exit
[link]: stage-link.md#status-of-the-full-argument-at-the-pin
[batch]: stage-batch.md#choosing-a-batch
[heap]: ../../../../Silmaril/SSA/StageDemand/Heap/Defs.lean
[result]: ../../../../Silmaril/SSA/StageDemand/Heap/Thms.lean
[client]: ../../../../tests/ssa/stage-demand/Client.lean
[demand]: ../../../../tests/ssa/stage-batch/Delayed.lean
[progress]: ../../../../Silmaril/SSA/StageReader/Progress/Defs.lean
[forward]: ../../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyS4/Defs.lean
[wait]: ../../../../Silmaril/SSA/StageDemand/Defs.lean
[rest]: ../../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazy/Defs.lean
[take]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolBeside/Defs.lean
[generic]: ../../../../Silmaril/SSA/StageDemand/Thms.lean
[boundary]: ../../../../Silmaril/SSA/StageDemand/Boundary/Thms.lean
[check]: ../../../../tests/ssa/stage-demand/check.sh
