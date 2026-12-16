# Neel Krishnaswami’s SSA validity proofs

**Neel Krishnaswami** developed *ssa-v2* and the proofs at
`6e048a653d77c3682827cb4f9676d39c2986063a` (16 December 2026).
Silmaril publishes them with his permission. The [notice](../../../NOTICES/KrishnaswamiSSA/README.md)
records the original pin `80df7eaef18731316a51ccf036a32b6eb662b033`
and third-party credits. The [preceding release](krishnaswami-bridge.md)
remains available. Silmaril supplied the module layout, aliases and checked clients.

Import [`Silmaril.SSA.KrishnaswamiValidity.Thms`](../../../Silmaril/SSA/KrishnaswamiValidity/Thms.lean)
for the public API. The following example uses a narrower import.

## H2 gives validity on pool runs

[H2](../../../Silmaril/SSA/KrishnaswamiValidity/Thread/PoolValidSafe/Thms.lean)
takes coinductive safety and **two** monotonicity proofs. Enlarging the
known name set must preserve both the return post `Q` and the stop post `Sp`.
Fixed posts satisfy both premises.

```lean
module

import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms

open SSA Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W Fml X : Type}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

-- Fixed posts are monotone. A thread with empty stop post cannot be at a live stop.
example (Q : Set (X × Part 𝔸 W Fml))
    (h : M.SafeDRev sem (fun _ => Q) (fun _ => ∅) D c p) :
    SC.Pool.ValidRuns M sem (fun _ => Q) (fun _ => ∅) D c p :=
  h.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)

```

[`SSA.SC.Pool.ValidRuns`](../../../Silmaril/SSA/KrishnaswamiValidity/Thread/PoolValid/Defs.lean)
requires support of the initial tree. It quantifies over nominal environments,
larger initial name sets, thread IDs, tables and optional tokens satisfying
`Start`, `StopOk` and `Fits`. Every state reachable by finitely many
pool steps and environment moves must satisfy `OkAt`.

| Clause | Observable at the reached name set |
| --- | --- |
| R-f, `OkAt.nofault` | No thread has a local fault, including a fault hidden by another thread’s resources. |
| R-r, `OkAt.out` | Every outbox entry belongs to the distinguished thread and satisfies `Q`. |
| R-s, `OkAt.stop` | If that thread is **still in the pool at a stop node**, its current part satisfies `Sp`. |

The [client](../../../tests/ssa/krishnaswami/ValidityPool.lean) uses
reflexive reachability at a stop node. After a stop step,
`Step.gone_of_stop` proves the thread absent. R-s does not inspect a
residual part at that point. `KeptS` tracks the distinguished thread’s
own stop post while the pool invariant tracks the token. `keptS_one`
initializes it and `KeptS.reach` preserves it across both kinds of move.

The [independent run triples](comparisons/run-validity.md) instead test a
completed stop and its suffixes. The [standard heap examples](comparisons/natural-order.md)
and [order on fault-free runs](comparisons/no-fault.md) have their own
premises. Importing H2 does not identify these predicates.


[`ValidRuns.mono` and `ValidRuns.conseq`](../../../Silmaril/SSA/KrishnaswamiValidity/Thread/PoolValid/Thms.lean)
enlarge the initial known set and weaken both posts respectively.
Neither requires post monotonicity. `StopOk.anti` handles the token
premise in the opposite direction. H2 gives one implication in partial
mode. It gives no converse, progress, fairness or termination guarantee.

The source is `lean/SSA/SC/Thread/{PoolValid,PoolValidSafe}.lean` at
`32d52321` and `notes/concurrent/invariant-safety.md` §1.1.
The kernel constants live in `SSA.Pool` and `SSA.Machine.SafeDRev`.
The thread headers also export the new `SSA.SC.Pool` names.

## Recheck

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiValidity.Thms
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiValidity.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/ValidityPool.lean
node tests/ssa/krishnaswami/check_docs.cjs
```
