# Moving an overwrite across a loop that forgets pointers

**On the standard heap, the two loops agree even if the overwrite
erases the last occurrence of a pointer.** Check the equation for one
round and use a converted round without thread formers. The original
round and the common exit may fork, join or use locks.

[**Neel Krishnaswami**][notice] posed the silent conversion conjecture
in *ssa-v2*, `notes/concurrent/ghost.md`, case (c), lines 315–331 at
`40205948d21147ae5b2b42aff969102051e0c930`. These are independent
proofs for his [order on runs][orders]. See also the [third-party
sources][papers].

## Which equation do I check?

Let `h = put j` write the number `j` into the cell at the input
address and return that address. Require `HasCell M` at the original
input type `M`. The old value and the other cells, tokens and
obligations are unrestricted. Type the original round `t` at `M`,
the converted round `u` at `holds j` and the exit `e` at their
common exit type. Partial validity suffices.

With `;` denoting stoup substitution, check
`t ; edge h ≃ h ; u`. The left side converts only backedges.
Then [`SSA.LoopConversion.HeapCoverage.overwrite`][labels] proves
`fix e t ≃ h ; fix e u` if `u.Local`. Local rounds can read,
write, allocate, free, choose and loop. The premise is equality
on runs. It requires neither a derivation in the equation calculus
nor a comparison of the ranks of the rounds.

The [concrete client][client] starts with a pointer in the owned
cell. Each round allocates a fresh cell pointing to the current
address, frees the current cell and continues at the fresh address.
The original writes at entry and also writes a different number and
restores the first before allocation. The converted program writes
once before the loop and then after each free. The client proves
total validity of the allocation and free beside any frame, uses
`undo` to prove the semantic square, and proves that the
[name retention condition][pointer] fails on a singleton heap.

## Why do finite histories suffice here?

It is possible to match every finite prefix using different runs.
Infinitely many marked observer moves must occur on **one** run.
The [heap argument][words] supplies that run when the receiving
program is a base tree lifted into a one-thread pool.

1. [`domain_step`][domain] bounds the new heap domain by the old
   domain and freshly bound names. Otherwise framing a singleton
   cell at a new, nonfresh key would give overlapping ownership.
2. [Read each exact observer history][scene] from the initial
   reservation. Remove an old address from consideration whenever
   the observer and table occupy it. The base thread can never
   acquire that address again. Its tokens stay fixed. The same
   argument applies while a return is pending.
3. [Choose a prefix][inf] with an infinitely marked continuation
   that minimizes the number of remaining addresses plus one.
   Charge zero if the observer has consumed the result. Along any
   continuation that still admits infinitely many marks, this cost
   stays fixed. Take one receiving run matching that prefix.
4. From there the receiver can remain idle. Each further finite
   match certifies that the next observer move fits beside the
   fixed heap. [Extend a finite permutation][replay] on each move,
   preserving earlier public names and keeping newly minted names
   away from private allocations. The mark is unchanged. After
   consumption there is no receiver left to schedule.

This uses the SC test for infinitely many marks, which imposes no
fairness obligation on the receiving thread. The infinite suffix
can rename fresh names. The proof claims inclusion of the mark test,
without requiring literal equality of infinite histories.

## Other receivers and conversions

All the names below are in `SSA.LoopConversion.HeapCoverage`.

| API | Hypotheses and conclusion |
| --- | --- |
| [`inf_of_words`][words] | At one named observer, a known, fitting base receiver that matches every exact finite history and final observer state inherits the mark test from any source pool. Local heap actions and equivariant assertion semantics suffice. |
| [`leR_iff`][words] | For a receiver equivalent on runs to a lifted base tree, source validity and inclusion of ends, finite coverage, joint stuckness and autonomous divergence at each observer state characterize the full order. [History reflection][hist] gives the exact finite matches. |
| [`backward`, `backward_of_eq`][labels] | The order `t ; edge h ≤ h ; u` gives `fix e t ≤ h ; fix e u`. Check one-way silence `h ; ⊥ ≤ ⊥` at the immediate exit type and locality of `h` and `u`, or their equality on runs to local representatives. |
| [`simulation_of_eq`, `standard`][labels] | A two-way square and a [forward backup][aux] give equality. The backup supplies silence and the opposite order. The former theorem accepts equivalent local representatives. The latter supplies the standard machine hypotheses for local `h` and `u`. |

The label proofs use equivariance, no invention and locality of the
machine. They use finite branching up to renaming of the internal
steps in the [divergence proof][div] at the sum of the immediate
exit and both feedback types. The finite-history argument itself
needs no branching bound. Comparing the loops before binding the
common exit keeps that exit free of locality restrictions.

[Recording writes](loop-silent-transfer.md) now supplies the
opposite order for any private terminating conversion. This removes
the backup premise for a local converted round. With a single
outcome, a joined original round instead allows an unrestricted
converted round.

**Still open here.** This does not settle case (c) for arbitrary
threaded converted rounds with no local representative, or construct
a forward backup for every silent terminating map. The
[recurrence theorem][rec] covers a different hypothesis on pools with
live children. The [history counterexample][counter] uses a different
resource model and leaves the unrestricted standard-heap question open.

## A conversion with several outcomes

`putUpTo n` can write any number from zero through `n`.
[Its backup][range] works even when the old value is a pointer.
Save this as `Example.lean`.

```lean
module
import Silmaril.SSA.LoopConversion.HeapCoverage.Thms
import Silmaril.SSA.LoopConversion.Range.Thms

namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref LoopConversion
open scoped ProdAlg

example {A : Type} [DecidableEq A] [Infinite A] (n : ℕ)
    {M : LTyR (thr A).parts [] loc} (own : HasCell M)
    {t u : Label (A := A) (.prod done loc) loc}
    (vt : CValidLab (.prod output M) t M)
    (vu : CValidLab (.prod output numeric) u numeric)
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A)
      output M numeric t u (putUpTo n)) (localRound : u.Local) :
    CEqLab (PoolOrders.SC.Std.poolEq A) output (.fix .stoup t)
      ((putUpTo n).ssubst (.fix .stoup u)) M :=
  HeapCoverage.standard
    (SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret output)
    vt vu sq (putUpTo_backup own n) (putUpTo_private n).1 localRound

end SSA.Designated.SC.Std.PrivateStore
```

From the repository root run

```sh
m=Silmaril.SSA.LoopConversion.HeapCoverage.Thms
lake build --wfail "+$m" +Silmaril.SSA.LoopConversion.Range.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Example.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/loop-conversion/HeapCoverage.lean
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[orders]: ../krishnaswami-pool-orders.md
[papers]: ../papers.md
[labels]: ../../../../Silmaril/SSA/LoopConversion/HeapCoverage/Thms.lean
[words]: ../../../../Silmaril/SSA/LoopConversion/HeapCoverage/Words.lean
[client]: ../../../../tests/ssa/loop-conversion/HeapCoverage.lean
[pointer]: loop-pointer.md
[domain]: ../../../../Silmaril/Proofs/SSA/LoopConversion/HeapCoverage/Footprint.lean
[scene]: ../../../../Silmaril/Proofs/SSA/LoopConversion/HeapCoverage/Scene.lean
[inf]: ../../../../Silmaril/Proofs/SSA/LoopConversion/HeapCoverage/Infinite.lean
[replay]: ../../../../Silmaril/Proofs/SSA/LoopConversion/HeapCoverage/Replay.lean
[hist]: ../../../../Silmaril/SSA/PoolTraces/History/Thms.lean
[aux]: loop-alternatives.md
[div]: loop-divergence.md
[rec]: recurrence.md
[counter]: history-uniformity.md
[range]: ../../../../Silmaril/SSA/LoopConversion/Range/Thms.lean
