# Replaying observations through a solo return

Import [`Silmaril.SSA.DeterministicThrough.Thms`][api]. The names below
work in both `SSA.Pool` and `SSA.SC.Pool`. The [client][client] takes
a completed run supplied by the caller and recovers its exact shape and
the observation comparison at its actual final reservation.

## What the endpoint promises

[Neel Krishnaswami][notice] proposed two conditions in *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14. The [definitions][defs]
and proofs here are independent Lean work using his SC pool semantics.

| Revision | Predicate | Obligation at each fitting, named singleton start |
| --- | --- | --- |
| `7b691110cf1b4674d6bfa5a0a45aeaf3c4f6554a` | `DetThru` | Replay from every autonomous endpoint with an empty pool, keeping the entire endpoint. |
| `eeb02c8ddbaf9f1044e4d16e05d08fde39321044` | `DetThruDone` | If interaction can empty the pool, a solo run can return with the original table and token. Replay from every such solo return. |

A solo run holds the observer fixed. Replay uses the **original observer**
with all its moves enabled. `ShLeB387` carries finite observations up to
permutations fixing the starting names, and preserves infinite runs. It
does not compare joint deadlock. The historical condition is vacuous at
a start with no solo completion. Krishnaswami independently identified
the blocked-child obstruction to sequencing in (H7).

[**`DetThruDone.clean`**][clean] shows that every solo empty endpoint has
the form `Cfg.oneRet T t z r o`. Freeze the observer's moves and observe
that exact endpoint. The revised condition supplies a return from which
the endpoint can be observed. There is no step left. Renaming fixes the
starting table, id and token, so only the value and returned part may
change. `DetThruDone.thru` now gives the historical predicate with no
extra machine assumptions.

## Deterministic base trees (T1)

Use [`DetThru.thrF` or `DetThruDone.thrF`][base] with W1, equivariance of
the machine and formula semantics, no invention, persistence for the
actions in the tree, supported code and determinacy on the owned world.
I0 excludes an enabled action with an empty result set. Neither theorem
requires the input part to be supported by the minimum reservation.
The two `.ret` lemmas need no I0.

`through_of_exit_total` takes a single outcome on the owned world and
requires totality on runs only when the base tree has an exit. The
[refinement header][ref] exposes the separate steps. An interactive
completion entails a base exit. Totality supplies a solo return.
Determinacy lets the replay use **any** solo completion. These facts do
not assert termination of all trees or schedules.

## Refinement and auxiliary names

Both conditions have the following laws under W1 and equivariance
of the machine and formula semantics.

| Law | Premises and result |
| --- | --- |
| [`.of_le` (T2)][order] | From `LeRet c d` and replay at `d`, obtain replay at `c`. The revised law also takes `NbR` at `c` with the empty stop post. |
| [`.forget` (T3)][reserve] | If `D` supports the code, replace the minimum reservation `D ∪ s` by `D`. The part can use further names at a fitting start. |
| [`.reverse_of_quiet` (T7)][order] | Given `LeRet c d`, replay and nonblocking at `d`, and no autonomous divergence at any fitting quiet start of `d`, conclude `LeRet d c`. |

For T2, freeze moves to transfer the exact endpoint from the lower to
the upper thread. More and fewer names reconcile the two final
reservations. For revised T2, `DetThruDone.not_div_of_return` excludes
divergence whenever the upper thread has a clean solo return. A lower
thread that cannot diverge or block reaches an empty pool. Its endpoint
transfers to the upper thread and must therefore be clean.

For T3, enlarging the reservation can change freshly chosen names.
Replay is transported back under a permutation fixing the original
names. The observer is again free to move. For T7, the quiet observer
owns the original observer's part. The lower thread reaches an empty
endpoint. From there it can replay all the upper thread's observations.
Upper nonblocking gives the separate comparison of joint deadlock.
Nondivergence is essential even on the [standard heap][conv].

## Determinacy (T6)

Both [`.of_single` laws][witness] use T1, T2 and T3 with the historical
`SSA.Pool.DetR`, which supplies a deterministic base bound at a finite
enlargement. They take W1, equivariance, no invention, persistence for
all actions, I0 and code support. The same hypotheses give nonblocking
from this witness.

Import [`Silmaril.SSA.DeterministicThrough.Model.Thms`][model] for
`SSA.V4b3f8f5b.SC.Pool.DetR`, the inductive version.

* `.of_model` takes the single-witness sequencing and loop laws
  `SSA.SC.DetSeq` and `SSA.SC.DetLoop` on a designated model.
* `.standard` needs only code support and inductive determinacy on
  the standard SC heap. The [released equivalence][iff] supplies the
  witness. No bind or loop law for arbitrary replay predicates is used.

The [model client][laws] removes a private reservation below a
deterministic bound and derives two-way refinement given total-mode
safety. Neither application assumes support of the input part at `D`.

## Reproduce the checks

```sh
p=Silmaril.SSA.DeterministicThrough.Model.Thms
k=Silmaril.SSA.Krishnaswami
d=tests/ssa/deterministic-through
make check CHECK_TARGETS="+$p +${k}DetRuns.Thread.EffRBind.Thms +${k}PoolRunsTot.Thread.PoolTotDiv.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true "$d/Base.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true "$d/Laws.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true --run "$d/Audit.lean"
lake env leanchecker --fresh "$p"
```

[api]: ../../../../Silmaril/SSA/DeterministicThrough/Thms.lean
[defs]: ../../../../Silmaril/SSA/DeterministicThrough/Defs.lean
[base]: ../../../../Silmaril/SSA/DeterministicThrough/Base/Thms.lean
[clean]: ../../../../Silmaril/SSA/DeterministicThrough/Clean/Thms.lean
[ref]: ../../../../Silmaril/SSA/Refinement/DeterministicPools/Through/Thms.lean
[client]: ../../../../tests/ssa/deterministic-through/Base.lean
[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[order]: ../../../../Silmaril/SSA/DeterministicThrough/Order/Thms.lean
[reserve]: ../../../../Silmaril/SSA/DeterministicThrough/Reservation/Thms.lean
[witness]: ../../../../Silmaril/SSA/DeterministicThrough/Witness/Thms.lean
[model]: ../../../../Silmaril/SSA/DeterministicThrough/Model/Thms.lean
[iff]: ../../../../Silmaril/SSA/KrishnaswamiDetRuns/Thread/Compatibility/Thms.lean
[conv]: ../../../../tests/ssa/krishnaswami/DetConv.lean
[laws]: ../../../../tests/ssa/deterministic-through/Laws.lean
