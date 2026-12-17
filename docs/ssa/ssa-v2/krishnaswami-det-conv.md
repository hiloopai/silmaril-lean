# Reversing refinement below a deterministic SC thread

**On the standard SC heap, Neel Krishnaswami’s converse (C) holds.**
If `c ≤ d` on runs, the upper thread `d` has inductive determinacy
and its initial pool cannot diverge, then `d ≤ c`. The two threads have
the same observations in the return order.

Krishnaswami [states the property][defs] in *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.13 (C) and
`lean/SSA/SC/Thread/EffRConv.lean`, revision
`990f4482dfe327f5a27021e26ae4f34469b577f9`. He leaves it as a
hypothesis there. Silmaril proves the [standard instance][standard]
and the [single-witness theorem][thread] (17 December 2026).
The [earlier return and bottom converses](comparisons/krishnaswami-pool-runs-ro.md)
retain their original owners.

The [determinacy rule for pool equality](krishnaswami-det-order.md)
applies this result to choice absorption at the standard model.

## Exact premises and a weaker test

The names below are in `SSA.V4b3f8f5b.SC.Pool`.

| Result | Scope |
| --- | --- |
| `DetConv.standard` | Krishnaswami’s exact proposition for the standard machine and thread semantics, at every nominal result type. |
| `DetConv.reverse_of_quiet` | For a historical single witness, only fitting starts beside `Env.quiet` must exclude initial divergence. No input-part support premise. |
| `DetConv.of_single` | Derive (C) on another machine if inductive determinacy gives a single witness at supported inputs. |

(C) takes `supp p ⊆ D`, `LeRet M sem D c d p` and
`DetR M sem D d p`. It excludes `Sys.Div` from the one-thread pool
of `d` at **every** larger reservation, table, thread name, optional
token and observer state. The observer need not be named and the
start need not fit. This concerns autonomous divergence from the
initial pool. It does not quantify over all reached states or forbid
infinite interaction with the observer.

The two generic results take W1, persistence of every action,
machine equivariance, no invention of names, equivariant formula
semantics and (I0), which excludes a step returning `some ∅`.
The standard instance supplies all six laws and uses
[`DetR.standard_iff`](krishnaswami-det-runs-thread.md) to recover a
single deterministic base bound. For a proof by induction
without that reduction, use
[`SSA.Pool.detConv_of_progress`](comparisons/deterministic-through.md)
under the same six laws. `SSA.Pool.reverse_of_inductive` needs only
quiet nondivergence at fitting starts and omits part support.

## How one finite exit suffices

The [proof][proof] distinguishes two cases.

1. If there is no fitting start, both validity proofs already support
   the trees. `LeR.of_not_hasStart` gives the reverse comparison.
2. Otherwise extend a fitting start by the bound’s private names
   and choose a stationary observer. Initial nondivergence yields
   a finite run to a non-bottom state with no internal step. A
   deterministic bound implies nonblocking under (I0), so the pool
   there must be empty. The comparison transfers this end to the
   lifted base tree. A base tree with no exit on the owned state
   would keep a live thread through every step and observer move.

Thus the base tree has an exit. Its determinacy excludes divergence
on the owned state once it has an exit. [Pool reversal][rigid] now
applies to the base bound at the enlarged reservation. Transitivity
and forgetting the private names give the desired comparison at `D`.
No separate premise about termination of the base tree or existence
of a fitting start is needed.

## Why divergence matters

The [client][client] uses total-mode safety to supply the exact
nondivergence premise. It also shows strict refinement on any nonempty
owned heap. One thread is bottom. The other frees the whole heap and
then diverges. Both are deterministic, but only the second allows an
observer to claim the released cells. Bottom is below the releasing
thread and the converse fails, even with all input names reserved.

## Import and checks

```lean
module
import Silmaril.SSA.KrishnaswamiClosedRuns.Std.DetConv.Thms

open SSA.Designated.SC.Std
example (A : Type) [DecidableEq A] [Infinite A] :
    SSA.V4b3f8f5b.SC.Pool.DetConv (model A).Mt (thr A).sem :=
  SSA.V4b3f8f5b.SC.Pool.DetConv.standard
```

Run from the repository root.

```sh
m=Silmaril.SSA.KrishnaswamiClosedRuns.Std.DetConv.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Thms +Silmaril.SSA.RunEffects.DetLoop.Separation"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/DetConv.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/krishnaswami/DetConvAudit.lean
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

See the [author notice][notice]. At this revision the SHA-256 of
`lean/SSA/SC/Thread/EffRConv.lean` is
`c576def5257b9f5e02b3a0427cce8cb42014c4ad3f1e4e0ac36872346322b233`.
The SHA-256 of `notes/concurrent/invariant-safety.md` is
`6ab6f151a10a5b46dd3052c16b0f45196a12dd1a7b2e2890c8f89e280c03a4c2`.

[defs]: ../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/EffRConv/Defs.lean
[thread]: ../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/EffRConv/Thms.lean
[standard]: ../../../Silmaril/SSA/KrishnaswamiClosedRuns/Std/DetConv/Thms.lean
[proof]: ../../../Silmaril/Proofs/SSA/KrishnaswamiClosedRuns/Thread/EffRConv.lean
[rigid]: ../../../Silmaril/SSA/Refinement/DeterministicPools/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/DetConv.lean
[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md#effects-on-sc-runs
