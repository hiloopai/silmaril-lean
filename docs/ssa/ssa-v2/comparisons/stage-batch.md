# How many rounds suffice before a marked move?

[Neel Krishnaswami][notice] proposes batching a loop until its observer
can mark progress in *ssa-v2*, `notes/concurrent/refinement.md` §4.15(f),
revision `b8884ccbb1015da71537e83bd9d5c1c0ff11c642`. A shut gate lets
the observer collect an exit. It blocks collection of feedback until
an earlier move has opened the gate.

[StageBatch][api] proves that **every sufficiently large positive batch
works** for a sound one-thread start. The result, the invariant for
lifted loops and the examples are independent Silmaril developments.
The prefix and mark proofs adapt Krishnaswami's [loop prefix][author]
and [infinite stage argument][stage].

## Choosing a batch

Start one thread `t` at `Tree.dagger c a`, beside observer `E` in
state `q`. Supply the following to `eventually_inf`.

* [W1][w1] says that the support of a joined heap is the union of
  the two supports. The reservation `D` contains `t`.
* [Sound][sound] holds at the original start. At **every reachable
  state**, the pool fits, no thread faults and the current reservation
  supports each active tree.
* [Inf][inf] holds at that same start. It allows a finite path to an
  actual marked move and requires this progress to continue indefinitely.
  Running threads forever without marks would not suffice.

The theorem uses the library's nominal instances for formulas, action
arguments and replies, and final results. No nominal instance for the
feedback type or naming law for `E` is required.

There is an `n > 0` such that **for every** `m ≥ n` the gated system
has an infinite marked run. Replace the thread by `Tree.rounds c m a`.
Keep the same table, ID, part, token, reservation and observer state.
The [resuming observer][loop] starts with an empty rest pool and
`E.part q`. The gate starts shut, with auxiliary marking and exception
both constantly false.

For a prescribed finite reach, marked move and infinite marked suffix,
`marked_prefix` relates both endpoints of the mark by
[Krishnaswami's `FRelOf`][rel]. The batch reaches the first endpoint,
takes a marked move and admits an infinite marked suffix with the
gate open. Its prefix may already contain marks. The theorem selects
runs existentially. It neither preserves a fixed infinite schedule
nor gives a numerical bound on the prefix length.

If the underlying observer can already make such a move,
`immediate` transfers it **without any preceding step** for every
width. At zero, the thread is at `ret (inr a)`. Binding that tree
to the original `Tree.go c` gives exactly `Tree.dagger c a`, by
[Krishnaswami's `Tree.rounds_go`][loop]. The observer can mark
before the thread returns or any feedback is collected. Merely
designating the initial observer state as marked does not supply
the move. For positive widths [StageLink's `Tree.go_rounds`][link] identifies
the original continuation with that of the batched body.

## Why the strict gate suffices

1. In [`lifted_out`][lifted], the unbounded lifted loop is the original
   loop with each return injected on the left. Relate the whole round
   pool to one with the injection removed. At each active tree, the
   same node has correspondingly related children. Krishnaswami's
   `Step.rel` and `Move.rel` preserve this relation, including at forks.
   Every returned value in the outbox is an exit.
2. In [the prefix proof][proof], `resume_split_sound` projects the
   chosen finite reach to the lifted loop. Since there is no feedback
   to collect, the path passes the gate. This replaces the separate
   lifted `Valid` hypothesis in `loop_prefix_runs` for the singleton
   start. `cut_reach` gives a threshold for reproducing a related
   endpoint in the gated system. Raise that threshold to at least one.
3. The underlying marked move passes the gate from either flag.
   Its target flag is true. Project the marked suffix and use
   `gate_open` there. With auxiliary marking false, collecting a round
   result cannot mark the collection itself.

For a liberal observer with false auxiliary marking, this gives the
real system used in [StagePrefix][prefix]. Its first-collection cut
applies directly there. Transferring a real move to a lazy response
still needs the split endpoint hypotheses of `gate_response`.
This result assumes original soundness and supplies no comparison of
two bodies, reader, absorption, `LinkOk` or `Unif`.

## A sharp threshold on the standard heap

The [countdown body][heap] feeds back `k` times before returning a
constant result. Beside a liberal observer that can mark a quiet move
immediately, every positive width works. This client uses the batched
continuation and applies `StagePrefix.first_inf`.

A [second liberal observer][delayed] waits for the result. In the
original pool the thread returns, the underlying observer marks its
collection and then marks quiet moves forever. In the batch, collection
from the **round** sends the exit to the rest pool. The underlying
observer can mark when it takes the result from there.

[`threshold`][threshold] proves `Inf (batch m k) ↔ k < m`. At smaller
widths, including `m = k`, the batch returns feedback. The rest pool
is empty, the observer cannot move and the shut gate prevents feedback
collection. At larger widths the batch tree is always the same exit,
so existence at one sufficiently large width implies existence at all
of them. Thus there is no width uniform in the input even for this
fixed body and observer.

## Reproduce

```lean
module
import Silmaril.SSA.StageBatch.Thms

#check SSA.Pool.StageBatch.lifted_out
#check SSA.Pool.StageBatch.immediate
#check SSA.Pool.StageBatch.marked_prefix
#check SSA.Pool.StageBatch.eventually_inf
```

From the repository root, build the [StageLink clients][link] first.

```sh
set -eu
make check CHECK_TARGETS="+Silmaril.SSA.StageBatch.Thms +Silmaril.SSA.StagePrefix.Thms +Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms"
out=.lake/build/lib/lean/tests/ssa/stage-batch
mkdir -p "$out"
for c in Heap Delayed Threshold Replay; do
  lake env lean -DautoImplicit=false -DwarningAsError=true -o "$out/$c.olean" "tests/ssa/stage-batch/$c.lean"
done
lake env lean -DwarningAsError=true tests/ssa/stage-batch/Audit.lean
lake env leanchecker --fresh 'tests.ssa.«stage-batch».Replay'
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/StageBatch/Thms.lean
[author]: ../../../../Silmaril/SSA/KrishnaswamiLoopRuns/Thread/PoolLoopCong4/Thms.lean
[stage]: ../../../../Silmaril/SSA/KrishnaswamiLoopRuns/Thread/PoolLoopCong5/Thms.lean
[w1]: ../../../../Silmaril/SSA/Krishnaswami/Run/Defs/Defs.lean
[sound]: ../../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolInv/Defs.lean
[inf]: ../../../../Silmaril/SSA/Krishnaswami/Run/Sys/Defs.lean
[loop]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolLoopCong4/Defs.lean
[rel]: ../../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolResume/Defs.lean
[link]: stage-link.md
[lifted]: ../../../../Silmaril/Proofs/SSA/StageBatch/Lifted.lean
[proof]: ../../../../Silmaril/Proofs/SSA/StageBatch/Marked.lean
[prefix]: stage-prefix.md
[heap]: ../../../../tests/ssa/stage-batch/Heap.lean
[delayed]: ../../../../tests/ssa/stage-batch/Delayed.lean
[threshold]: ../../../../tests/ssa/stage-batch/Threshold.lean
