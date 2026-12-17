# Equality of SC thread trees on valid runs

**[Neel Krishnaswami][notice]**, *ssa-v2*, `notes/concurrent/refinement.md`
§4.15, stage 2, row 4, revision
`212a869c4e9041f8e76f2ae708ad5dfabe25f039`,
note blob `6bc5c38013dacb6d0f13840fb0ee101735d7c458`.
Silmaril's independent formulation and proofs date to 2026-12-17.
The historical releases retain their original interfaces.

## What each side guarantees

Import [RunCong.Interface.Thms][api] and open `SSA.Designated.SC`.
`PoolRelRuns T Q Sp D c d p` gives three facts at the **same**
reserved names `D` and owned part `p`.

- `valid` and `valid'` give `Pool.ValidRuns` for the two trees with
  return post `Q` and principal stop post `Sp`.
- `equiv` gives both directions of the [five-observation order][order],
  including joint deadlock. The order by itself leaves returns unrestricted.

The [abstract interface][defs] is `EqSemRuns T`. D8 supplies symmetry,
transitivity and reflexivity on the valid domain. D9 supplies sequencing,
iteration and fork. D10 adds an owned frame. Forgetting removes temporary
names and records support of the returned part. The interface keeps the
post growth and support conditions of the corresponding SC rules.

## Assemble the pool interpretation

`EqSemRuns.poolOf` takes W1, persistence of the lifted machine's
actions, machine equivariance, no invention of names and the following
three congruences. The thread model supplies equivariance of formulas.
Each congruence has its own [proposition][defs] in
`SSA.Designated.SC.RunCong`.

| §4.15 row | Input | Use in row 4 |
| --- | --- | --- |
| 1 | `BindRight T` | Compare continuations after a common run-valid prefix. |
| 2 | `Iter T` | Compare loops in one direction while preserving the invariant on reentry. |
| 3 | `Frame T` | Extend the symmetric comparison at an empty stop post by a common frame. |

[Row 3](run-cong-frame.md) supplies `RunCong.frame` from W1 and
formula equivariance via `Pool.EquivRet.frame_runs`. Use
`EqSemRuns.poolOfBindIter` with the ordinary SC model hypotheses
(equivariance, no invention, W1 and local actions) to supply this
row and the lifted machine hypotheses automatically. Rows 1 and 2
are explicit proof inputs to this constructor.

The [proof][proofs] changes the continuation before changing the
prefix. Row 1 supplies validity of the intermediate tree for the
unrestricted return post needed by `Pool.EquivRet.bind_left`.
Two applications of `Pool.ValidRuns.bind` retain the requested post
at the endpoints. In the loop proof only the **exit** component of
the sum post is weakened for the order. Two validity proofs retain
the full post. Framing uses `Pool.ValidRuns.frame` on each side.

The other rules are independent of rows 1–3. Fork still requires
both nodes to be valid. At each fresh id, compare the child for its
stop post and the parent on the remaining part with the new handle.
Forgetting requires support of both trees and the constant post.
It uses `ValidRuns.forget_const` followed by `ValidRuns.names` and
`EquivR.forget`. The abstract frame and forget rules also retain
the support hypotheses on the owned parts.

## Relate the interfaces

- At growing posts, `PoolRelRuns.of_poolRelR` takes the historical
  [pool equality][old] to the new one. The new rules do not infer
  threadwise `SafeD` from `ValidRuns`.
- `PoolRelRuns.Reg` and `PoolRelRuns.Lab` compare denotations at
  every admitted part. The label case also reserves the names of
  the incoming value. Both retain the names post of the exit type.
- `Reg.of_poolR` and `Lab.of_poolR` accept the historical
  `CEqReg` and `CEqLab` for `EqSem.poolR`. Under W1,
  `Reg.refl_iff` and `Lab.refl_iff` identify the reflexive domain
  exactly with partial SC validity on runs. Neither implies termination.
- The [run-effect API](../run-effects.md) receives the directional
  orders from `Reg.le` and `Lab.le`. Under W1, `Reg.partial_iff`
  and `Lab.partial_iff` transport partial typings both ways, even
  for a different requested exit type. A total typing still needs
  the destination's total triple. This argument transfers no
  historical segment effect.

## Check

The [client][client] uses only the public header. The [audit][audit]
checks ownership of historical and new names, module coverage, import
visibility and all transitive axioms through opaque proof bodies.

```sh
m=Silmaril.SSA.RunCong.Interface.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/run-cong-interface/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/run-cong-interface/Audit.lean
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/RunCong/Interface/Thms.lean
[defs]: ../../../../Silmaril/SSA/RunCong/Interface/Defs.lean
[proofs]: ../../../../Silmaril/Proofs/SSA/RunCong/Interface/Rules.lean
[old]: ../../../../Silmaril/SSA/KrishnaswamiOpSpecs/Conc/EqPoolR/Defs.lean
[order]: ../krishnaswami-pool-orders.md
[client]: ../../../../tests/ssa/run-cong-interface/Client.lean
[audit]: ../../../../tests/ssa/run-cong-interface/Audit.lean
