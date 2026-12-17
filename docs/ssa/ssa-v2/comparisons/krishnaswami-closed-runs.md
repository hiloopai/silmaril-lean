# Closed sequentially consistent executions from validity on runs

[**Neel Krishnaswami**][credit] proves that a locally valid main cannot
reach a scheduler fault. He also characterizes its possible exits,
divergence and joint deadlock by observations of the pool beside a fixed
frame. These are his *ssa-v2* proofs of (K5) and (P5) on runs at
`990f4482dfe327f5a27021e26ae4f34469b577f9`. See
`notes/concurrent/theorems.md` and `notes/concurrent/refinement.md`
§§4.6, 4.8 and 4.15, stage 2, row 7.

For substitution into programs with holes, use [his contextual adequacy
theorem for extended outcomes](krishnaswami-closed-contexts.md).

## Start with a heap frame

[Import the seven modules][root] through `Thread.PoolAdequacy.Thms`.
In Krishnaswami’s [N5 example][n5], a child receives the zero cell
through a contract allowing any value. The child stops, the parent
joins it and reads the cell. The contract is too broad for threadwise
safety with the exact zero-cell postcondition. The actual runs satisfy it.

```lean
module
import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacy.Thms
import Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Thms

open SSA SSA.Nom SSA.SepAlg

example (l : ℕ) {f w : Heap ℕ} (j : Join (Heap.single l (.num 0)) f w) :
    ¬ (Std.modelD16 ℕ).Mt.withSched.Faults (run (St.init (Std.n5 l).forget)) w := by
  have hl := Finset.mem_singleton_self l
  have owned : supp (Heap.single l (Val.num 0)) ⊆ {l} := by
    rw [Heap.supp_single, Val.supp_num]
    exact Finset.singleton_subset_iff.mpr hl
  exact SSA.SC.Pool.validRuns_not_faults Heap.w1
    (SSA.Ref.ModelD16.mt_equivariant Std.equivariantD16) (Std.n5_validRuns hl) owned j
```

The [N6 client][client] goes further. A hypothetical one after the
join would lead to a read of an absent cell. No threadwise return post
suffices. Using Silmaril’s [N6 pool proofs][n6] with Krishnaswami’s
`validRuns_not_faults` and `ShowsFinS.exitsTo_closed_runs`, the client
rules out reachable faults **and exhibits a unit exit with the original
whole heap** for every joining frame. It instantiates the empty frame
explicitly. Existence of this exit alone says nothing about other schedules.

## Choose the theorem

The names below are available in `SSA.SC.Pool`. For a named start,
supply `ValidRuns M sem Q (fun _ => ∅) D c k`, W1 (support of a join
is the union of the supports), and a fitting product `(w, τ)` of the
singleton pool and frame `g`. Both tables are empty and the main has no
stop token. The known set `D` contains the main id, the run-token domain
`τ.2.2.dom` and the supports of `g` and `k`.

| Observation | Entry point | Additional assumptions and conclusion |
| --- | --- | --- |
| Initialization | [`ValidRuns.relRuns_closed`][p6] | The named start gives [`RelRuns`][p3]. No machine equivariance is needed yet. |
| Fault | [`not_faults_closed_runs`][p6] | Equivariance excludes every reachable scheduler fault. [`validRuns_not_faults`][root] instead takes empty tokens, `supp h ⊆ D` and `Join h f w`. It enlarges the known set to include the frame. |
| Exit | [`exitsTo_closed_iff_ends_runs`][p6] | Equivariance, `NoInvent` and `supp w ⊆ D`. Each exit corresponds to a completed pool, a main output and a fitting final world. The result binds final names outside `D`. |
| Divergence | [`diverges_closed_iff_divAt_runs`][p6] | Equivariance. Scheduler divergence is equivalent to `DivAt` beside the idle frame. |
| Blocking | [`blocked_closed_iff_stuckAt_runs`][stuck] | Equivariance and I0, meaning `M.step a w ≠ some ∅` for every base action and world. Blocking is equivalent to `StuckAt`. |
| Exit inclusion | [`ShowsFinS.exitsTo_closed_runs`][root] | Equivariance, `NoInvent`, validity of both endpoints, and finite observation inclusion at names contained in `D`. The proof derives the whole-world and run-token bounds. |

Already have related states? Use the `_of_rel` theorems.
[`exitsTo_closed_iff_of_rel`][p5] uses the names actually made along
the run and needs no `NoInvent`. [`RunG.res_eq_runs`][p6] explains
exactly where that extra hypothesis enters the support formula.

## How the proof works

* [`RelRuns.forward`][p4] matches a scheduler step fresh for the known
  names by a finite run making no names followed by a step with the
  same label. [`Machine.PoolReaches.chain`][p2] renames steps to meet
  freshness while preserving an equivariant endpoint predicate.
  Applying it to an immediate fault contradicts
  [`RelRuns.not_poolFault`][p5].
* [`RelRuns.backward`][p4] matches a pool step or strictly decreases
  the number of live entries without making names. The decrease
  prevents silent removals from accounting for infinite progress.
  [`RelRuns.divG` and `RelRuns.poolDiverges`][p5] transfer divergence
  in the two directions.
* [`RelRuns.settle`][stuck] removes ended entries when nothing is
  enabled. In the reverse direction `not_enabled` uses I0 and excludes
  bottom. See the [independent counterexamples][ind] for the name
  bounds and the role of I0.

## Versions and verification

The [file digests][delta] cover six changed modules and the new
`PoolClosedStuckRuns` relative to
`e04d168ec2635047a28e811ac3a9ae083c458cab`.
The [name map][names] records 49 additions, 16 new proofs of earlier
statements and both declarations moved with `Env.still`.
The remaining 86 declarations are unchanged. Silmaril reuses their
released definitions and the idle environment, including its action.
The reproofs live in `SSA.ClosedRuns.SC.Pool` so older proofs and
aliases stay available. Added methods on existing types also have
their source spellings in `SSA.SC.Pool`.

Krishnaswami’s `SSA.SC.Pool.RelRuns` uses state validity with
unrestricted return and stop predicates and main-only outputs.
The [independent `SSA.Pool.RelRuns`][ind] takes an explicit post.
The author modules do not import that development. Silmaril adapted
the layout and identifiers, wrote the clients and checked the
correspondences on 17 December 2026.

```sh
m=Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacy.Thms
r=Silmaril.SSA.Refinement
make check CHECK_TARGETS="+$m +Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Thms +$r.NaturalOrder.Transfer +$r.RunValidityBridge.Source"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/ClosedRuns.lean
lake env leanchecker --fresh "$m"
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[root]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/PoolAdequacy/Thms.lean
[p2]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/PoolClosed2/Thms.lean
[p3]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/PoolClosed3/Defs.lean
[p4]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/PoolClosed4/Thms.lean
[p5]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/PoolClosed5/Thms.lean
[p6]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/PoolClosed6/Thms.lean
[stuck]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/PoolClosedStuckRuns/Thms.lean
[n5]: ../../../../Silmaril/SSA/KrishnaswamiRuns/Std/ValidNotSafe/Thms.lean
[n6]: ../../../../Silmaril/SSA/Refinement/NaturalOrder/Transfer.lean
[client]: ../../../../tests/ssa/krishnaswami/ClosedRuns.lean
[ind]: run-cong-closed.md
[delta]: ../delta-closed-runs.tsv
[names]: ../closed-runs-names.tsv
