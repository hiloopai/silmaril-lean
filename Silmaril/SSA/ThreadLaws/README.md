# Fork equations in Neel Krishnaswami’s *SSA v2*

**Neel Krishnaswami** authored the calculus, models, pool semantics, equations
and the path-based fork-join proofs adapted here.
The [source notice](../../../NOTICES/KrishnaswamiSSA/README.md) records attribution,
permission and third-party provenance. This topic extends the unchanged port at
`80df7eaef18731316a51ccf036a32b6eb662b033`. The equations and their interpretation appear in
`lean/SSA/Conc/EqPoolGoals.lean`, `lean/SSA/Conc/Term.lean` and
`notes/concurrent/proofs-laws.md` (L2). Krishnaswami identifies the missing
tree restriction in the latter file at `8b1cafb7222b70b267058771f45656953ae21437`.
The proofs use his later table and step lemmas from
`lean/SSA/Thread/PoolThSet.lean` and `PoolLawAhead.lean` via the public
`KrishnaswamiExtensions` headers.

Import [Thms](Thms.lean). The names below are in `Silmaril.SSA.ThreadLaws`.

| Equation | Public declarations | Scope |
|---|---|---|
| Fork and immediately join | `forkJoinAt_of_equivariant`, `forkJoin_childStops` | All typed regions. On raw trees, no path to a return may enter a nested fork child. The body may block, diverge or fork. |
| Exchange two forks | `forkFork`, `forkForkAt` | The continuation receives both original ids in their original argument positions. |
| Finish a child before the parent’s region | `forkFirst` | The child is local and totally valid on its own part with the obligation token. The parent’s region may use locks and threads. |
| Move a fork past a region | `forkPast` | The parent’s initial region is local and totally valid on the retained part. The child may use locks and threads. |

All four typed statements use `PoolEqAt` and require validity on both sides.
The tree statements use `PoolEqT`, hence require safety on both sides at
each part being compared. For `forkFirst` and `forkPast` pass the first
projection of the pinned total judgment’s validity. The effect bound is
unneeded. Exchange and the path-based fork-join equation use machine
equivariance and W1 (support of a product is the union of the supports).
`forkFirst`, `forkPast` and the original `forkJoinAt` and `forkJoin_scoped`
also use no invention of names and locality of machine actions, the model
hypotheses I8 and I9. Locality of machine actions is distinct from
`CTm.Local` on a region.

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

A typed fork already sequences its child with stop. [Scoped](Defs.lean)
closes this construction under ordinary nodes, bind and iteration, and
excludes stop on the main branch. `scoped_region` proves the discipline
for every region denotation. These results leave the pinned field unchanged.

## Krishnaswami’s weaker path condition

[SSA.Tree.ChildStops](ChildStops/Defs.lean) inspects **all finite paths**
to a return, including paths that no run takes. None may contain the child
response of a fork. A child can fail to terminate. The [path lemmas](ChildStops/Thms.lean)
include `ChildStops.child` and `NoRet.bind_eq`, which make the nested child
independent of the substituted continuation. Safety of the serial tree with
empty stop postcondition excludes a reachable stop of the main thread.

- `Scoped.childStops` proves the implication. `SSA.Ref.CTm.den_stops`
  and `SSA.Ref.CTm.den_childStops` cover labels at every entry and regions,
  independently of any validity or effect derivation.
- `childStops_stop_not_scoped` separates the predicates on raw trees.
  `ReservedName.separates` and `ReservedName.equiv` separate them **on the
  two-sided safety domain**. In the standard heap model a nested fork has
  an extra parent stop for name zero. If zero is known, freshness excludes
  that edge. Both sides are safe on the empty part and agree as pools.
- `Nested.not_childStops` identifies the offending child edge of the
  counterexample. We do not assert that the path condition is necessary for
  equivalence at any particular continuation or starting part.

The [machine-level API](ForkJoin/Thms.lean) works at arbitrary universes.
`SSA.Pool.LeS.fork_join` uses the two safety premises and `ChildStops`.
The simulation skips the outer fork, stop and join with a decreasing index.
`SSA.Pool.LeS.join_fork` additionally uses W1 and equivariance of the machine
and formula interpretation to reserve a child name, then simulates the body
and rejoins. `SSA.Pool.EquivS.fork_join` combines them. The model-level
theorem needs no nominal action on the discarded result type.

### Revised child typing

Import [Silmaril.SSA.ThreadLaws.Revised.Thms](Revised/Thms.lean) separately.
`forkJoin_childStopsRev` and `forkJoinAtRev` apply the same comparison to
the revised release safety check at `dc2923236a7349a66e9b3a9670d6590f23c112b5`.
The pool observations and typed denotations are shared.

`forkJoinAtRev_of_child` constructs parallel validity for a child checked
under a pure fact `Φ` entailed by `P ∗ F`, given validity of the parent
starting at join. It requires precision of `P` only in environments where
`P ∗ F` is satisfiable. Purity transfers the fact from the incoming part
to the child’s part at the same environment. Instantiate the resource-free
exit assertion with `obsAny` in partial mode, or with `obsA` and
`CValidRegTRev.forget` in total mode. Serial validity remains a premise.
The conclusion gives partial validity and pool equivalence. It does not
infer totality, an effect bound or a new syntactic derivation.

### Sources and changes

The following proofs are adapted from Krishnaswami’s *SSA v2* at
`d313f96b7fd926454ca15d676f23000fc438d9ce`. Paths are relative to `lean/SSA/`.

| Source | ThreadLaws counterpart |
|---|---|
| `Thread/ChildStops.lean` | `ChildStops` path API, closure under substitution and iteration |
| `Thread/PoolThSet.lean`, `Thread/PoolForkJoin.lean` | `Step.carry_ren` and the intermediate pools in [Middle](../../Proofs/SSA/ThreadLaws/ForkJoin/Middle.lean) |
| `Thread/PoolAheadSim.lean`, `Thread/PoolLawForkJoin.lean` | The join case in [Ahead](../../Proofs/SSA/ThreadLaws/ForkJoin/Ahead.lean) and both [simulations](../../Proofs/SSA/ThreadLaws/ForkJoin/Simulation.lean) |
| `Thread/PoolLawGoals.lean`, `Conc/ChildStops.lean` | Model specialization and typed statements. The proof of the typed invariant here factors through `Scoped`. |

The [revised validity proof](../../Proofs/SSA/ThreadLaws/Revised.lean)
specializes Krishnaswami’s `Conc/Thread.lean` proof at
`711cf0cab4de013945e8ec850db0aa752b2a2165`. Its premises correspond to
`CDerOn.fork_pure` and `CDerOn.forkTotal_pure` in `Conc/MetaDerived.lean`
(decision 43). Silmaril adds the comparison with `Scoped`, the two
separating examples, the revised applications and the independent structural
proofs of the four typed equations.

## Observations and proof

The comparison quantifies over the pinned named environments, starting
tables, tokens and known names. `Ends` observes the exact final pool with
no active threads and the environment state. `Covers` observes a reachable
environment state, and `DivAt` additionally requires possible internal
divergence there, including bottom. `Infs` observes runs with infinitely many
accepting environment moves. The final set of known names is existential.
The equations do not assert equality of scheduler histories or fairness.

The [independent structural proofs](../../Proofs/SSA/ThreadLaws) first move an enabled local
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
lake build --wfail Silmaril.SSA.ThreadLaws.Thms Silmaril.SSA.ThreadLaws.Revised.Thms
lake env leanchecker --fresh Silmaril.SSA.ThreadLaws.Revised.Thms
scripts/check-layout.sh
```
