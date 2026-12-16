# Neel Krishnaswami’s later proofs for the original SSA calculus

**Neel Krishnaswami** developed these proofs in *ssa-v2* through
`dc2923236a7349a66e9b3a9670d6590f23c112b5`. Silmaril publishes the
adaptations with his permission. The Git tree for `lean/` at this revision
is `74a0f7494e28988cb695f7de7da3f266e2967536`. See the
[original guide](ssa-krishnaswami.md) and
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) for authorship and sources.

These results use the judgments at `80df7eaef18731316a51ccf036a32b6eb662b033`.
Import `Silmaril.SSA.KrishnaswamiExtensions.Thms` or choose one of the
headers below. For each file `lean/SSA/Thread/X.lean` the public import
is `Silmaril.SSA.KrishnaswamiExtensions.Thread.X.Thms`.
All names in the table are in the `SSA` namespace. Result numbers refer
to `notes/concurrent/theorems.md`.

| Claim | Header | Results |
| --- | --- | --- |
| L2 | `PoolLawGoals` | `Ref.poolLaw_joinJoin`, `Ref.poolLaw_detachJoin`, `Ref.poolLaw_detachDetach`, `Ref.poolLaw_detachNewlock`, `Ref.poolLaw_detachAcquire`, `Ref.poolLaw_detachRelease`, `Ref.poolLaw_detachDestroy`, `Ref.poolLaw_detachFork` |
| P9 | `PoolUnbridgeOrder` | `Pool.Le.refNom`, `Pool.Equiv.agreeNom`, `Pool.equiv_thrF_iff` |
| G5 | `TEqUnif` | `Machine.TEq.unif` |

## Scope and adaptations

**Pool equations.** A `Ref.PoolEqT` proof compares pools where both
programs are safe. The simulations in `PoolLawAhead`, `PoolLawJoin`,
`PoolLawDetach`, `PoolThSet` and `PoolLawDetachFork` account for
interleaved moves and preservation of thread identifiers. Together with
`newlockDestroy`, `acquireAcquire` and `acquireRelease` from the pin,
the eight new laws cover 11 of 15 fields of `Ref.PoolThreadLaws`.
`forkJoin`, `forkFork`, `forkFirst` and `forkPast` are outside these
results. Pool effect preservation is a separate question.

Silmaril supplied a precision premise for the release case of
`Pool.TAct.unframe_hdl` and propagated it through the simulation.
At the pin the release clause of safety does not guarantee a precise
formula. Only `Ref.poolLaw_detachRelease` needs an extra hypothesis,
`∀ p, LocksPrecise T.sem p`. Silmaril’s new `Std.poolLaw_detachRelease`
discharges it with `Std.thr_precise`.

**Embedding.** `PoolUnbridge` and `PoolUnbridgeRun` recover a run of a
model tree from a run of its embedding. The equivalence with agreement
along frames in `Pool.equiv_thrF_iff` starts at a token-free part. It
requires both embedded trees to be safe to return, support bounds,
equivariance, no invention of names and W1. This result covers embedded
trees and leaves unbounded comparisons of arbitrary thread trees open.

**Loops.** The trees may iterate over different states related by a
supported map. Both bodies must be safe at their respective invariants,
and the body equation must hold on entries of the first invariant.
Silmaril added `∀ p, LocksPrecise sem p` to the node argument and
`Machine.TEq.unif`. The pinned `Machine.TEq.dagger` keeps its original,
weaker premises. Uniformity here concerns equality at a type.

## Verification

```sh
lake --wfail build +Silmaril.SSA.KrishnaswamiExtensions.Thms
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiExtensions.Thms
```
