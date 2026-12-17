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

## Reproduce the checks

```sh
p=Silmaril.SSA.DeterministicThrough.Thms
d=tests/ssa/deterministic-through
make check CHECK_TARGETS="+$p"
lake env lean -DautoImplicit=false -DwarningAsError=true "$d/Base.lean"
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
