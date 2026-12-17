# Contextual refinement with typings on runs

**A pointwise order between two typed fillings gives a fault-free
comparison in every run-typed closing SC program.** This includes
each of the earlier threadwise tests, even for fillings that cannot
have a threadwise type. For possible blocking, assume I0 or use the
exact test below.

[**Neel Krishnaswami**][credit], *ssa-v2*, `notes/concurrent/refinement.md`
§4.15, rows 6–7 and (B3), at
`26b65f27bbb41acd9277548fd81c824699bcaaa2`. See his
`lean/SSA/SC/Thread/PoolHolesR.lean`, `PoolAdequacyR.lean` and
`lean/SSA/SC/Conc/EqPoolRuns.lean`.
The [contextual order][defs], [retyping proof][proof] and
[client][client] are independent Silmaril contributions. They use
Krishnaswami's pools, scheduler and equations and the previously
proved [substitution (P4)](run-cong-holed.md) and
[closed adequacy (P5–P6)](run-cong-closed.md).
Krishnaswami’s later [closed scheduler proofs](krishnaswami-closed-runs.md)
at `990f4482` have a separate public API.
For his run-typed grammar, see the [comparison and RA adequacy](ra-run-contexts.md).

## What a test observes

A test is a `Pool.HoledRuns` program with the given hole contracts,
a non-stopping main thread and initially empty tokens. Its known
names include the filling support. Children can stop. Any compatible
heap frame is allowed. `CtxLe` requires `Fill.HasRuns` on both sides
and inclusion of the scheduler's `outPlus` in every test. Inclusion
requires two nonfaulting answers. `CtxEq` is mutual refinement.

| [API][api] in `SSA.RunContexts` | Claim |
| --- | --- |
| `out`, `ctxLe_iff` | Given both typings and `Fill.LeR`, ordinary outcomes transfer. Contextual refinement holds exactly when possible scheduler blocking transfers in every test. |
| `ctxLe`, `ctxEq` | I0 discharges the blocking condition. `CtxLe.test` gives inclusion. `CtxEq.outPlus` gives equality, including nominal exits, divergence and possible blocking. |
| `regionLe` | A region refinement and the upper region's partial typing give contextual refinement. The lower typing follows from the order. |
| `regionEq` | An equation `CEqRegRuns (EqSemRuns.pool T …) L r r' P` gives contextual equality at `regTy L P`. |
| `retype`, `closing` | Each `HoledRev` derivation embeds with any growing upper bounds on its return and stop posts. For closing tests take all returns and no stops. |
| `hasRuns`, `CtxLe.threadwise`, `CtxEq.threadwise` | Growing hole posts allow conversion of threadwise filling typings. To recover the earlier *relation*, supply both threadwise typings. |

The first two rows use W1, persistent actions, machine equivariance,
no invention of names and equivariance of satisfaction. The region
theorems use W1, locality, equivariance, no invention and I0 on the
base machine. I0 excludes an action with outcome `some ∅`. It
does not exclude joint deadlock. Neither the conversion of programs
nor restriction to the earlier tests needs machine laws.

## Why the domains differ

The [old equality][old] quantifies over `HoledRev` and requires
`HasRev` of both fillings. To convert a program, keep the exact
intermediate bind post, fork contracts and loop invariant. Their
growth properties are already in the grammar. At consequence,
compose the postcondition inclusions before retyping the premise.
This avoids imposing growth on every post in the derivation.

The [standard-heap client][client] uses Krishnaswami's
[N6](natural-order.md). Its child stops with the zero cell it owned.
Its parent joins and tests the cell. The child contract allows any
value, so the threadwise join rule would have to accept a branch
that frees an occupied cell and reads it again.

* `contextual` proves N6 and immediate return agree in **every**
  run-typed context at the exact zero-cell contract.
* `excluded` refutes the earlier `Fill.CtxEqR` at that contract.
* `observed` retypes the bare hole and transfers an actual singleton
  scheduler answer in every disjoint frame.

These are semantic contexts. The result assumes a pool comparison or
semantic equation. It neither derives a calculus equation nor claims
that contextual tests recover the open pool order.

The [fork-law client](run-fork-order.md) applies `regionEq` to an owned
write and exhibits the updated heap as a reachable scheduler result.

## Reproduce

```lean
module
import Silmaril.SSA.RunContexts.Thms

#check SSA.RunContexts.regionEq
#check SSA.RunContexts.CtxEq.outPlus
#check SSA.RunContexts.CtxEq.threadwise
#check SSA.RunContexts.ctxLe_iff
```

```sh
m=Silmaril.SSA.RunContexts.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.RunCong.Closed.Examples.Thms +Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/run-contexts/Client.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RunContexts
```

The audit counts zero ported source topics and checks all declarations
of the independent modules, including private proof dependencies.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/RunContexts/Defs.lean
[api]: ../../../../Silmaril/SSA/RunContexts/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RunContexts/Retype.lean
[old]: ../../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolAdequacyR/Defs.lean
[client]: ../../../../tests/ssa/run-contexts/Client.lean
