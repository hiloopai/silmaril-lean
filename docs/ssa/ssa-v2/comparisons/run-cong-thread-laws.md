# SC thread laws on valid runs

[**Neel Krishnaswami**][notice], *ssa-v2*, `notes/concurrent/refinement.md`
§4.15, stage 2, row 9, at `212a869c4e9041f8e76f2ae708ad5dfabe25f039`.
**All fourteen fields hold with partial endpoint validity on runs.**
The two laws that move a local computation retain its total triple.

Krishnaswami defined the SC machine, the five observations, the laws and
the original simulations. The Silmaril proofs dated 17 December 2026
adapt his `lean/SSA/SC/Thread/PoolLaw*`, `PoolChildRun`, `PoolForkJoin`
and `PoolSwap` proofs to reachable states. They leave the historical
[thread interface][old] and all release modules unchanged.

## Proof index

The [tree theorems][trees] are in `SSA.Pool.EquivR`. Each comparison
includes completion, finite observation, divergence, infinitely marked
runs and reachable deadlock. The [region theorems][regions] are named
`SSA.Designated.Ref.poolLaw_<field>_runs`. The public common library
calls the five-clause region equality `PoolEqAtR`.

| Field of [`PoolThreadLawsRuns`][goals] | Tree theorem | Resource or program condition |
| --- | --- | --- |
| `forkJoin` | `fork_join_runs` | `Tree.ChildStops c` for the body |
| `forkFork` | `fork_fork_runs` | The continuation receives the same two ids in the same argument positions |
| `joinJoin` | `join_join_runs` | Both join handles follow from the valid starts |
| `detachJoin`, `detachDetach`, `detachNewlock`, `detachAcquire`, `detachRelease`, `detachDestroy` | `detach_past_runs` | A thread node other than fork or stop |
| `detachFork` | `detach_fork_runs` | Move detach into the parent only |
| `newlockDestroy` | `newlock_destroy_runs` | The fresh lock is destroyed immediately |
| `acquireRelease` | `acquire_release_runs` | Ownership of the **whole** unlocked cell |
| `forkFirst` | `fork_first_runs` | Total local child on every admitted split, `ChildStops` for the parent body |
| `forkPast` | `fork_past_runs` | Total local parent region on every admitted split |

All nine tree equivalences take `W1`, machine equivariance and
equivariance of formula satisfaction. Join-join, detach and both lock
cancellations allow any indexed stop post, without monotonicity. The
other laws use an empty stop post for the principal. Fork-first and
fork-past also require persistence, no invented names and no blocked
base action (`step ≠ some ∅`). This last condition allows a join or
acquire to wait. No termination premise is added for the other threads
or the observer.

`SSA.Designated.Ref.poolThreadLaws_runs hE hI hW1 hL hnb Es 𝓔`
assembles the fields. The first eleven use `PoolEqTRuns` at a supported
part. `poolEqAt_of_runs` applies such a law at every region entry.
The last three take `(scRuns T).ValidReg` at the original precondition.
Fork-first keeps the pure frame and entailment of the original total
child judgement. Fork-past keeps the original frame for the total
parent judgement. The [standard heap instance][std] discharges the
model assumptions. Acquire-acquire and the six laws based on structural
first-segment agreement are outside row 9.

## Why reachable states suffice

* [`LeR.of_valid_pools`][common] starts both pools beside the same
  observer. [`Sound.runHead`][heads] extracts only the current node
  requirements. Its continuation predicate is `True`. Each next
  requirement must be proved again from a reached state.
* [Detach][detach] takes one step to get the next node's permissions
  without the handle. [Fork-fork][ff] takes one reversed fork to
  recover the second split. Precision and cancellation then identify
  the two child parts.
* [Fork-join][jf] unframes the body's next action using the child's
  current permissions. A child at stop owns the promised part by
  absence of faults. The principal cannot stop by the empty stop post.
* [Fork-first][first] and [fork-past][past] use the total local run
  lemma. [Observer moves][follow] preserve reachability of the
  second pool up to the fork. The residual simulations match deadlock
  as well as the other observations. For [region fork-past][regproof],
  precision follows at any fitting start. If precision fails, neither
  side has such a start, since fitting depends on the part and table.
  The proof never assumes that the precondition has a model.

## Public client

Save as `Client.lean` and run the commands below from the repository root.

```lean
import Silmaril.SSA.RunCong.ThreadLaws.Std.Thms

open SSA SSA.Designated SSA.Designated.Ref SSA.Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {X Z : Type} [Nominal A X] [Nominal A Z]

example (hE : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
    (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X) (hc : Tree.ChildStops c)
    (D : Finset A) (p : Part A W T.Fml) (hp : supp p ⊆ D)
    (hl : Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkT T P Q c fun a => joinT T a r) p)
    (hr : Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => r) p) :
    Pool.EquivRet I.Mt T.sem D (forkT T P Q c fun a => joinT T a r)
      (Tree.bind c fun _ => r) p :=
  poolLaw_forkJoin_runs hE hw P Q c r hc D p hp hl hr

example : PoolThreadLawsRuns (SSA.Designated.SC.Std.thr ℕ)
    (SSA.Designated.SC.Std.effSem ℕ) (SSA.Designated.SC.Std.eff ℕ) :=
  SSA.Designated.SC.Std.poolThreadLaws_std_runs

#print axioms SSA.Pool.EquivR.fork_first_runs
#print axioms SSA.Pool.EquivR.fork_past_runs
#print axioms SSA.Designated.Ref.poolThreadLaws_runs
```

```sh
m=Silmaril.SSA.RunCong.ThreadLaws.Std.Thms
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[old]: ../../../../Silmaril/SSA/KrishnaswamiRunTriples/Conc/EqPoolRGoals/Defs.lean
[goals]: ../../../../Silmaril/SSA/RunCong/ThreadLaws/Defs.lean
[regions]: ../../../../Silmaril/SSA/RunCong/ThreadLaws/Thms.lean
[trees]: ../../../../Silmaril/SSA/RunCong/ThreadLaws/Trees/Thms.lean
[heads]: ../../../../Silmaril/SSA/RunCong/ThreadLaws/Trees/Defs.lean
[std]: ../../../../Silmaril/SSA/RunCong/ThreadLaws/Std/Thms.lean
[common]: ../../../../Silmaril/Proofs/SSA/RunCong/ThreadLaws/Common.lean
[detach]: ../../../../Silmaril/Proofs/SSA/RunCong/ThreadLaws/Detach.lean
[ff]: ../../../../Silmaril/Proofs/SSA/RunCong/ThreadLaws/ForkFork.lean
[jf]: ../../../../Silmaril/Proofs/SSA/RunCong/ThreadLaws/JoinFork.lean
[first]: ../../../../Silmaril/Proofs/SSA/RunCong/ThreadLaws/ForkFirst.lean
[past]: ../../../../Silmaril/Proofs/SSA/RunCong/ThreadLaws/ForkPast.lean
[follow]: ../../../../Silmaril/Proofs/SSA/RunCong/ThreadLaws/Follow.lean
[regproof]: ../../../../Silmaril/Proofs/SSA/RunCong/ThreadLaws/Regions.lean
