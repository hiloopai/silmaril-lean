# Fork equations in Neel Krishnaswami’s *SSA v2*

**Neel Krishnaswami** authored the calculus, models, pool semantics and equations.
The [source notice](../../../NOTICES/KrishnaswamiSSA/README.md) records attribution,
permission and third-party provenance. The declarations in this topic are new
proofs and a correction on the unchanged port at
`80df7eaef18731316a51ccf036a32b6eb662b033`. Their source counterparts are
`lean/SSA/Conc/EqPoolGoals.lean`, `lean/SSA/Conc/Term.lean` and
`notes/concurrent/proofs-laws.md` (L2). Krishnaswami identifies the missing
tree restriction in the latter file at `8b1cafb7222b70b267058771f45656953ae21437`.
The proofs use his later table and step lemmas from
`lean/SSA/Thread/PoolThSet.lean` and `PoolLawAhead.lean` via the public
`KrishnaswamiExtensions` headers.

Import [Thms](Thms.lean). The names below are in `Silmaril.SSA.ThreadLaws`.

| Equation | Public declarations | Scope |
|---|---|---|
| Fork and immediately join | `forkJoinAt`, `forkJoin_scoped`, `scoped_region` | All typed regions. A sufficient structural restriction on raw trees is [Scoped](Defs.lean). The child may block, diverge or fork. |
| Exchange two forks | `forkFork`, `forkForkAt` | The continuation receives both original ids in their original argument positions. |
| Finish a child before the parent’s region | `forkFirst` | The child is local and totally valid on its own part with the obligation token. The parent’s region may use locks and threads. |
| Move a fork past a region | `forkPast` | The parent’s initial region is local and totally valid on the retained part. The child may use locks and threads. |

All four typed statements use `PoolEqAt` and require validity on both sides.
The tree statements use `PoolEqT`, hence require safety on both sides at
each part being compared. For `forkFirst` and `forkPast` pass the first
projection of the pinned total judgment’s validity. The effect bound is
unneeded. Exchange uses machine equivariance and W1 (support of a product is
the union of the supports). The other proofs also use no invention of names
and locality of machine actions, the model hypotheses I8 and I9. The model
hypothesis on machine actions is distinct from `CTm.Local` on a region.

## Why the raw fork-join field fails

`Tree.bind` substitutes at every return, including returns inside a raw
fork’s child. In `Nested.nestedBody` the inner parent joins that child and
then diverges. On the parallel side the inner child stops. On the serial
side substitution makes it inhale from an empty type, so it cannot return
and its parent cannot join it. Both trees are safe on the empty part of
Krishnaswami’s standard heap model. `Nested.parallel_diverges` and
`Nested.serial_not_diverges` separate the two pools in the still environment.
`Nested.not_forkJoin` and `Nested.not_poolThreadLaws` refute the unrestricted
equation and the conjunction of the pinned fields in this model.

A typed fork already sequences its child with stop. `Scoped` closes this
construction under ordinary nodes, bind and iteration, and excludes stop on
the main branch. `scoped_region` proves the discipline for every region
denotation. These results leave the pinned field and all other laws unchanged.

## Observations and proof

The comparison quantifies over the pinned named environments, starting
tables, tokens and known names. `Ends` observes the exact final pool with
no active threads and the environment state. `Covers` observes a reachable
environment state, and `DivAt` additionally requires possible internal
divergence there, including bottom. `Infs` observes runs with infinitely many
accepting environment moves. The final set of known names is existential.
The equations do not assert equality of scheduler histories or fairness.

The [proof modules](../../Proofs/SSA/ThreadLaws) first move an enabled local
step or fork to the front, even for a run that never schedules its thread.
Total safety permits induction over the local segment. For fork-first, the
child then waits at stop or has already deposited its part in the table. For
fork-join, the parent waits at join. In both cases the moving branch and the
serial thread execute the same scoped region with different frames. Precision
fixes each resource transfer. Other threads and environment moves preserve
the relation. Only the private stop and join can match zero serial steps,
and each decreases a natural number. After join the pools coincide. Reserving
the private id may require renaming allocations. The inverse renaming at
the starting state recovers exact finite observations.

## Check

```sh
lake build --wfail Silmaril.SSA.ThreadLaws.Thms
lake env leanchecker --fresh Silmaril.SSA.ThreadLaws.Thms
scripts/check-layout.sh
```
