# SC fork laws for programs typed on runs

**All three fields of Neel Krishnaswami’s [SC fork-law record][record]
hold on the standard heap.** Import the [standard law theorem][std]
and pass `SSA.RunForkOrder.stdForkLaws` as
the first argument to `SSA.SC.Std.satOrder_std` or
`SSA.SC.Std.satOrder_std_ofTrees`. The other premises of those
theorems are described in the [law assembly guide](krishnaswami-pool-runs-law.md).
For the two model premises see the [standard heap and observe-discard proofs](standard-laws-on-runs.md).

[**Neel Krishnaswami**][notice], *ssa-v2*, `notes/concurrent/refinement.md`
§4.15, stage 2, row 9 and (B2), `lean/SSA/SC/Conc/EqPoolRunsLaw.lean`
and `lean/SSA/SC/Std/SoundRunsOrder.lean`. The fork fields are the
same at `3e4adae77e3afa317270ccc6437a6a327a5cf402` and
`09a15d4ccecb905ab16935211bb858940ddeeda6`. This guide uses
`KrishnaswamiPoolRunsLaw`, where the latter revision asks for a
single return witness in the read-only discard rule. The fork proofs
are independent of that rule.

## Which premises suffice?

Krishnaswami supplied the calculus, SC machine, observations and
thread-law assembly. The independent [region proofs][proof] reuse the
[tree simulations on valid runs](run-cong-thread-laws.md). The
[adapter][adapter] supplies the author’s exact `SSA.Ref.PoolForkLawsRuns T 𝓔`
for any effect algebra `𝓔`. In each total judgment `ValidOrder.1`
is total safety. Its effect clause need not be converted to an older
effect interpretation.

| Field | Program change | Proof and conditions |
| --- | --- | --- |
| `forkJoin` | Replace an immediate fork and join by running the body inline. | [`poolLaw_forkJoin_runs`][join] requires `Tree.ChildStops` for the body. Both trees are valid on runs with no principal stop. |
| `forkFirst` | Finish the child before the parent prefix, then continue with the prefix’s result. | [`forkFirst`][regions] needs a local child, total safety on its part with the child’s obligation token, and a pure fact entailed by the input. Any total exit contract suffices. |
| `forkPast` | Move the parent prefix before the fork, exchanging the result and handle binders. | [`forkPast`][regions] needs a local prefix, totally safe on the parent’s part of `P.assn.star F`. |

Both region theorems require partial validity of **both complete programs**
at the same contract. They return `PoolRelRuns.Reg`, retaining the
typed return posts along with mutual comparison on all five pool
observations. [`RunContexts.regionEq`](run-contexts.md) then gives
equality in every SC closing program typed on runs.

For `forkFirst` the pure fact holds on every admissible child part.
For `forkPast` the fork needs a precise precondition at each fitting
start. Precision identifies the child’s part, then cancellation
identifies the parent’s. If precision fails, validity excludes a
fitting start in either direction. Neither proof needs a globally
inhabited precondition or totality of the other threads.

[`forkLaws`][api] takes equivariance, no invention of names, W1,
locality of base actions and I0 (`step ≠ some ∅`). The last condition
allows threads waiting at a join or lock. The standard heap supplies
all five. Only equivariance and W1 are needed for `forkJoin`.

## Try the standard heap

```lean
module
import Silmaril.SSA.RunForkOrder.Thms

open SSA SSA.Designated.SC.Std

example : SSA.Ref.PoolThreadLawsRuns (thr ℕ) (eff ℕ) :=
  SSA.Ref.poolThreadLawsRuns SSA.Std.equivariantD16 Heap.w1 SSA.RunForkOrder.stdForkLaws
```

This combines Krishnaswami’s eleven other thread and lock laws with
the three fields above. The [client][client] uses his `child1` from
`lean/SSA/SC/Std/Example.lean`. The child gets a cell holding zero,
writes one, and gives it back at join. The parent prefix returns unit.
The client derives both endpoint typings, exhibits a starting part,
and proves the following.

* `contextual` compares the parallel and serial regions in all
  run-typed closing contexts.
* `framed` proves fault freedom and equality of `outPlus` with the
  direct write in every disjoint heap frame.
* `reachable` constructs a positive exit. The result is unit and the
  whole heap is updated at that cell alone. The fork identifier does
  not appear in the nominal result.

```sh
m=Silmaril.SSA.RunForkOrder.Thms
s=Silmaril.SSA.KrishnaswamiDesignations.Std
make check CHECK_TARGETS="+$m +Silmaril.SSA.RunContexts.Thms +$s.Example.Thms +$s.HeapAlongSteps.Thms +$s.AxAgree.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/run-fork-order/Client.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RunForkOrder
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[record]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsLaw/Conc/EqPoolRunsLaw/Defs.lean
[std]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsLaw/Std/SoundRunsOrder/Thms.lean
[join]: ../../../../Silmaril/SSA/RunCong/ThreadLaws/Thms.lean
[regions]: ../../../../Silmaril/SSA/RunForkOrder/Regions/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RunForkOrder/Regions.lean
[adapter]: ../../../../Silmaril/Proofs/SSA/RunForkOrder/Laws.lean
[api]: ../../../../Silmaril/SSA/RunForkOrder/Thms.lean
[client]: ../../../../tests/ssa/run-fork-order/Client.lean
