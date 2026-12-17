# A waiting child defeats two rules for pool determinacy

**T4 and T5 fail for the original through-endpoint predicate.** In
[Neel Krishnaswami’s][notice] *ssa-v2*, `notes/concurrent/invariant-safety.md`
§7.14 at `7b691110cf1b4674d6bfa5a0a45aeaf3c4f6554a`, the comparison
applies whenever steps of the pool alone leave no live thread. A parent
can return while a child is still waiting. Sequencing can then let that
child run.

Krishnaswami identified this obstruction to splitting a run in **H7**
and revised the condition at `eeb02c8ddbaf9f1044e4d16e05d08fde39321044`.
At `54a6cc9d1e617a33fcd017ce324b6fc3eac4483d` his
`lean/SSA/SC/Thread/DetThru.lean` uses the name `DetThru` for the
revised condition. The [Silmaril comparison][through] calls the two
conditions `SSA.Pool.DetThru` and `SSA.Pool.DetThruDone`, respectively.
The [heap example][defs] and [proofs][api] here are independent Silmaril
work. They also prove that the revised hypothesis excludes this prefix.

## What the pool can do

Initially the parent holds a whole lock protecting the empty resource.
It forks a child with an unheld half-share and retains the held half
and a fresh handle. The two halves agree on the lock invariant.

| Tree | Parent | Child | Outcome with a still observer |
| --- | --- | --- | --- |
| Prefix | Returns unit, keeping the lock | Waits to acquire it | The pool cannot empty. |
| Continuation alone | Releases and returns unit | None | Every autonomous end can reproduce the start’s observations. |
| Bind | Forks, releases, returns unit | Acquires, releases, then uses the standard flip to stop with its promised half or reach `⊥` | Both an empty pool and divergence are possible from the same start. |

The prefix satisfies the original predicate because there is **no**
autonomous end to test, even beside an observer capable of moving.
The continuation satisfies it at every part. The composed pool fails
at a fitting start with an empty observer part. Its empty endpoint has
no step, observer move or thread at bottom. The finite test with
predicate `True` and divergence flag `true` distinguishes the start
from this endpoint. Renaming any intermediate or final observation
leaves that test unchanged. No choice of fixed names can recover the
missing divergence.

## Proof index

Import [`Silmaril.SSA.DeterministicThroughBind.Thms`][api]. The following
names are in `SSA.DeterministicThroughBind`.

| Claim | Checked result and scope |
| --- | --- |
| T4 | `Lock.seq_counterexample` includes support, validity of the prefix for `Lock.mid`, determinacy and validity of every admitted continuation, validity of the bind and failure of its determinacy. The post is constant in the reservation, so later membership suffices. |
| T5 | `Lock.loop_counterexample` covers every entry of a growing invariant. Round zero continues with the held share. Round one releases and exits. `Lock.twice` and `Lock.dagger_eq` identify two unfoldings with **any** tail and the actual dagger with the failing tree. |
| Permutations and open pools | `no_div_of_through_empty` works for arbitrary states and reservations. `through_release` uses W1, supported code, a known lock and through determinacy at each released part. Krishnaswami’s `ARRel.mid` and `ar_isim` replay moves made before release. |
| H7 | `Lock.first_live` excludes solo completion. `Lock.first_assisted` uses `resume_split_sound` to exhibit completion with the continuation in the observer. Hence `Lock.first_not_done`. |

The counterexamples need only an infinite decidable name type in
`Type` and a reservation containing the lock. Their validity proofs
use `SafeDRev.validRuns`. The child has a precise stop post and the
parent cannot stop in place of returning. These results concern
sequentially consistent thread trees and pool observations. They
establish no failure of the inductive `DetR` rules, either revised
composition rule, or a typed equation. Transport of the split and
merge relations through permutations cannot supply the missing solo
endpoint in the original argument.

## Reproduce

The [client][client] uses natural numbers, lock 0 and parent 1. It
checks the fitting start, the divergence test with arbitrary fixed
names, both predicates on the prefix, and the loop with a bottom tail.

```lean
import Silmaril.SSA.DeterministicThroughBind.Thms

open SSA SSA.DeterministicThroughBind

example : Tree.dagger (Lock.body (0 : ℕ)) false =
    Tree.bind (Lock.first 0 ()) (Lock.next 0) :=
  (Lock.dagger_eq 0).trans (Lock.first_bind 0 () (Lock.next 0)).symm

#print axioms Lock.seq_counterexample
#print axioms Lock.loop_counterexample
#print axioms Lock.first_not_done
```

```sh
make check CHECK_TARGETS="+Silmaril.SSA.DeterministicThroughBind.Tests"
lake env leanchecker --fresh Silmaril.SSA.DeterministicThroughBind.Tests
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[through]: deterministic-through.md
[defs]: ../../../../Silmaril/SSA/DeterministicThroughBind/Defs.lean
[api]: ../../../../Silmaril/SSA/DeterministicThroughBind/Thms.lean
[client]: ../../../../Silmaril/SSA/DeterministicThroughBind/Tests.lean
