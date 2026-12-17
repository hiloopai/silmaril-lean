# Inlining a child and moving a fork on valid SC runs

Import [`Silmaril.SSA.KrishnaswamiForkRuns.Thms`][root] for
[Neel Krishnaswami’s][notice] three scheduling equivalences. Use
`SSA.SC.Pool.EquivR` or `SSA.V4b3f8f5b.SC.Pool.EquivR`. For one
direction use `LeR` with either ordering of the two words before
`_runs`. Both directions take the validity premises in the same order.

| Law | Original tree | Equivalent tree | Body conditions |
| --- | --- | --- | --- |
| [`fork_join_runs`][join] | Fork a child that runs `c` and stops. Join it and continue with `r`. | Run `c`, discard its result and continue with `r`. | `ChildStops c`. No locality or termination premise. |
| [`fork_first_runs`][first] | Fork the same child. Run `d` in the parent, join, then pass the result of `d` to `r`. | Run `c`, then `d`, then `r`. | `ChildStops d`. The child body `c` is local and total on the child's share. |
| [`fork_past_runs`][past] | Fork `cc`, run `d` and call `r` with the child id and the result of `d`. | Run `d`, fork `cc` and pass the same two arguments to `r`. | The parent prefix `d` is local and total on the parent's share. No termination premise on `cc`. |

## What to supply

All three laws take W1 for the world algebra, equivariance of the
machine and formula satisfaction, and
`ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D tree p`
for **each** tree. The principal thread may return any result but must
never stop. This restriction on the stop post still allows children to
stop. The separate [two-fork law](krishnaswami-fork-runs.md) allows
an arbitrary indexed stop post.

`ChildStops` rules out return leaves below a child edge of a nested
fork. It does not imply termination. For the two laws that move work
across a fork, supply `M.NoInvent`, `M.PersAct` for every base action
and `M.step a w ≠ some ∅` for all actions and worlds. Locality requires
every node of the selected prefix to be a frame-independent base action.
For **every** split `Join pc pp p` with `pc ∈ sem P`, supply witnesses
for `M.SafeDTotRev True` at `pc` for fork-first or at `pp` for
fork-past. The levels, posts, bound and obligations may vary with the split.

The [order][order] compares possible observations beside each fitting
named observer. It transfers completed pools, reachable observer states,
autonomous divergence at an observer state, infinitely many marked moves
and possible joint deadlock. It makes no claim that individual schedules
agree or that all schedules terminate.

## How the proof uses validity

1. [`LeR.of_pools_valid`][lift] gives the pool comparison both
   distinguished-thread invariants at a known, fitting singleton start.
2. [`Valid.safeDF` and `Sound.safeDF`][invariants] extract one safety
   unfolding at a live thread. The former retains the principal stop
   post. Both allow an arbitrary successor. The [body][body] and
   [parent][swap] step lemmas accept such an unfolding. To continue,
   the simulation uses the invariant at the state actually reached.
3. [`FJRel` and `JFRel`][joinrel] compare the immediate join with the
   inline body. [`OneLd`, `FSRel` and `BFRel`][firstrel] handle the
   lead up to the first step and the parent body around the join.
   The deadlock lemmas transfer a nonempty deadlocked pool after
   finitely many autonomous steps. For fork-past the proof reuses
   the delayed-fork relation `LkRel`.

The smaller [first-action header][valid] works even when no scheduling
law applies. With a fitting start and the empty stop post,
`ValidRuns.not_thrFault` gives **some** enlarged name set and token
option without an initial thread fault. At a base action,
`ValidRuns.step_ne_none` excludes `none` on the owned world. It does
not exclude `some ∅`. Without a fitting start, validity can be vacuous.

## Clients and versions

The [client][client] composes fork-first in reverse with fork-past.
It also applies fork-join to Krishnaswami's [N5 heap example][heap].
A child receives the cell at `l` with a contract that admits any value.
After the join the parent reads the cell. The client transfers the exact
post `l ↦ 0` to the inline read, builds a fitting start, rules out a
fault on the read and checks that the forked tree fails threadwise
safety at that exact post.

Krishnaswami wrote the Lean definitions and proofs in *ssa-v2* at
`e04d168ec2635047a28e811ac3a9ae083c458cab`. The `lean/` Git tree is
`0d460dec894a7eabb96d2c07770df38b2428bfa9`. The [file table][files]
lists all ten additions or changes under `lean/SSA/SC/Thread/` since
`4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1`, with SHA-256 hashes and
public imports. Silmaril adapted the layout and names and wrote the
guide and client. The scope is the SC thread model. The concurrent
[equation instances and standard soundness](krishnaswami-fork-assembly.md) use these laws.

The [declaration table][names] records 29 additions in
`SSA.V4b3f8f5b.SC.Pool`, 31 revisions and 16 proofs of unchanged
statements in `SSA.Ve04d168e.SC.Pool`. The first namespace groups
compatible additions with that edition. The file table dates the
proofs themselves. All additions have the `SSA.SC.Pool` spelling.
In `SSA.Pool` the nine tree laws keep their [independent proofs][independent].
The other 20 additions are available there too. Use the versioned
names for the revised relations and helpers. Earlier signatures and
aliases remain in place. The shared trees, configurations, invariants,
safety predicates and observation orders are imported from earlier headers.

## Run the checks

```sh
s=Silmaril.SSA.Krishnaswami
p=${s}ForkRuns.Thms
make check CHECK_TARGETS="+$p +${s}Dec16.Thread.PoolUnbridgeNode.Thms +${s}Runs.Std.ValidNotSafe.Thms +Silmaril.SSA.RunCong.ThreadLaws.Trees.Thms"
for client in ForkRuns ForkScheduling; do
  lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/$client.lean
done
lake env leanchecker --fresh "$p"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 24 KrishnaswamiForkRuns
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[root]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thms.lean
[join]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thread/PoolLawForkJoinR/Thms.lean
[first]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thread/PoolLawForkFirstR/Thms.lean
[past]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thread/PoolLawForkPastR/Thms.lean
[order]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[lift]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thread/PoolLawRuns/Thms.lean
[invariants]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thread/PoolLawForkJoin/Thms.lean
[body]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thread/PoolForkJoin/Thms.lean
[swap]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thread/PoolSwap/Thms.lean
[joinrel]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thread/PoolLawForkJoin/Defs.lean
[firstrel]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thread/PoolLawForkFirst/Defs.lean
[valid]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thread/PoolValidFirst/Thms.lean
[client]: ../../../../tests/ssa/krishnaswami/ForkScheduling.lean
[heap]: ../../../../Silmaril/SSA/KrishnaswamiRuns/Std/ValidNotSafe/Thms.lean
[files]: ../delta-fork-scheduling.tsv
[names]: ../fork-scheduling-names.tsv
[independent]: run-cong-thread-laws.md
