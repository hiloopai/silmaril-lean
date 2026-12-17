# Krishnaswami’s SC loop congruence on valid runs

**[Neel Krishnaswami][notice]** proves that pointwise refinement of
two run-valid bodies lifts to refinement of their loops. The rule
permits arbitrary bodies, including ones that fork or run forever.
It discharges both infinite observations left open by the
[finite loop proof](run-cong-interface.md#what-the-loop-proof-supplies).

Krishnaswami proposed this rule in *ssa-v2*, `notes/concurrent/refinement.md`
§4.15, stage 2, row 2 at `212a869c4e9041f8e76f2ae708ad5dfabe25f039`.
His [proof][proof] is from `5681a2c5c2862dfde90b9e54086289850220bc8f`.
Silmaril adapted names and imports, separated statements from proofs and
wrote the [clients][test] on 2026-12-17.

## Which rule to use

Import [`Silmaril.SSA.RunCong.Iter.Thms`][iter] for both developments.
Krishnaswami’s [rules][api] also have a narrower import,
`Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLeRLoopRuns.Thms`.
The three names below resolve to the same declarations in
`SSA.Pool` and `SSA.SC.Pool`.

| Rule | Conclusion |
| --- | --- |
| `ShowsInfS.dagger_runs` | Transfer autonomous divergence at the same observer state and the existence of infinitely many marked moves. |
| `LeRet.dagger_runs` | Both loops are valid on runs. Transfer finished configurations, reachable observer states, joint deadlock with a live thread, and both infinite observations from left to right. |
| `EquivRet.dagger_runs` | Lift mutual refinement of the bodies to mutual refinement of the loops. |

At every supported entry `(a, p) ∈ J D`, require both bodies valid
on runs and ordered there. A left return exits. A right return
re-establishes `J` at the names known on return. The principal stop
post is empty. Children may stop. Both functions have support in
the same finite `sd ⊆ D`. The ambient assumptions are W1,
`PersAct` for each action, machine equivariance, `NoInvent` and equivariant
formula semantics. There is no fairness or termination premise.

Krishnaswami also requires `J K ⊆ J D` when `K ⊆ D`.
For a common feedback value, [Silmaril’s independent
`LeRet.dagger_of_body_runs`](iteration-on-runs.md) removes this premise.
Neither proof needs inductive safety of the bodies for `J`.
For loops with a nonblocking or read-only promise, see
[Krishnaswami’s effect rules on valid runs](krishnaswami-effect-gen.md).

## How the infinite observations transfer

The [general hypotheses][hyp] allow two feedback types mapped into a
common type by `lam` and `rho`. They require comparison of the mapped
rounds at each length and the two finite loop observations (finished
configurations and observer reachability). For left entries in `K₀`,
every name of the feedback value must occur in `sd`, its image or its
part. The left invariant must be recoverable from a supported entry,
membership in `K₀` and a matching right entry. With a common invariant
and identity maps, `LoopHypRuns.same_runs` proves all these premises.

| Source in `lean/SSA/SC/Thread` | Public proof or reuse |
| --- | --- |
| [`PoolGuess`][guess] | `Sys.AgreeM.reach_both` and `inf_both` keep both readings of the prefix up to the first special move. |
| [`PoolLoopCong4`][boundary] | `BdrySound.take_runs` finds the actual feedback and part. The principal’s name stays reserved after its result is consumed. `Valid.noOut` rules out a second result, even from a surviving child. |
| [`PoolLoopCong5`][marked] | `infs_loop_runs` restarts with a new related pair only after a marked move. |
| [`PoolLoopCong6`][silent] | `divAt_loop_runs` halts the observer at the orbit of the requested state. Outside the bottom case a sufficiently long prefix forces a pool step on restart. Renaming restores the exact endpoint. |
| [`PoolLeRLoopRuns`][api] | `LeRet.dagger_runs` supplies `ShowsInfS.dagger_runs` to the earlier `LeRet.dagger_runs_of`. |
| [`PoolUnif2`][uniform] | `UnifHypRev.loopHyp_runs` retains `KeepsNames` in the forward direction. `loopHyp_rev_runs` constructs the reverse hypotheses. Both start from the earlier safety-based uniformity premises. |
| `PoolLoopCong3`, `PoolValidLoop`, `PoolValidSafe` | Reuse `Cfg.one_outD16`, `Step.pool_val_other`, `ValidRuns.rounds` and the existing implication from safety to run validity. |

The [versioned header][root] covers these nine changed thread files
and [`lean/SSA/SC/Conc/EqPoolRuns.lean`][pool]. In the latter,
`SSA.Ref.poolDaggerInf` supplies the two infinite clauses to
`SSA.SC.EqSemRuns.ofPool`. The resulting constructor
`SSA.SC.EqSemRuns.pool T hE hI hW1 hL` retains model equivariance,
`NoInvent`, W1 and locality of the base actions. See the
[SC equality interface](run-cong-interface.md) for its use.

The Git tree of `lean/SSA/SC/Thread` is
`756851e03411b26f1cc59bc40852d9f163bb19f4`.
The source `LoopHyp` becomes `LoopHypRuns`. The existing `BdrySound`
represents `Bdry`. Changed lemmas on that boundary have a `_runs`
suffix. Older safety-based records and rules retain their meanings.

## Reproduce

The [first client][test] applies `SSA.SC.Pool.LeRet.dagger_runs` to
Silmaril’s body predicates. The second assembles both infinite clauses
for distinct feedback types. To use Krishnaswami’s proof in the
[heap example](iteration-on-runs.md#fork-and-join-with-an-exact-heap-invariant),
replace `EquivRet.dagger_of_body_runs` by `EquivRet.dagger_runs` and
insert `(fun _ _ _ => subset_rfl)` after `(thrD16 ℕ).sem_smul` in
that application. The exact cell invariant is constant in the names.

```sh
m=Silmaril.SSA.RunCong.Iter.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/LoopRuns.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 10 KrishnaswamiLoopRuns
lake env leanchecker --fresh "$m"
```

The client checks the owning headers of 50 thread declarations, the SC
exports, record fields and selected earlier names. The [interface audit][owners]
checks the two pool declarations. The closure audit covers all ten topics,
follows dependencies through implementation modules and only permits
`propext`, `Classical.choice` and `Quot.sound`.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[test]: ../../../../tests/ssa/krishnaswami/LoopRuns.lean
[iter]: ../../../../Silmaril/SSA/RunCong/Iter/Thms.lean
[root]: ../../../../Silmaril/SSA/KrishnaswamiLoopRuns/Thms.lean
[pool]: ../../../../Silmaril/SSA/KrishnaswamiLoopRuns/Conc/EqPoolRuns/Thms.lean
[owners]: ../../../../tests/ssa/run-cong-interface/Audit.lean
[api]: ../../../../Silmaril/SSA/KrishnaswamiLoopRuns/Thread/PoolLeRLoopRuns/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiLoopRuns/Thread/PoolLeRLoopRuns.lean
[hyp]: ../../../../Silmaril/SSA/KrishnaswamiLoopRuns/Thread/PoolLoopCong4/Defs.lean
[guess]: ../../../../Silmaril/SSA/KrishnaswamiLoopRuns/Thread/PoolGuess/Thms.lean
[boundary]: ../../../../Silmaril/SSA/KrishnaswamiLoopRuns/Thread/PoolLoopCong4/Thms.lean
[marked]: ../../../../Silmaril/SSA/KrishnaswamiLoopRuns/Thread/PoolLoopCong5/Thms.lean
[silent]: ../../../../Silmaril/SSA/KrishnaswamiLoopRuns/Thread/PoolLoopCong6/Thms.lean
[uniform]: ../../../../Silmaril/SSA/KrishnaswamiLoopRuns/Thread/PoolUnif2/Thms.lean
