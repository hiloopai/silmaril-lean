# The whole lock and its last publication

Neel Krishnaswami posed RA-V in *ssa-v2*, `notes/concurrent/ra/proofs.md`
and `logic.md` (R6), at `b38772309c535fd1b8fd0c80639f50b3617641aa`.
See the [notice and original pin](../../../NOTICES/KrishnaswamiSSA/README.md)
and [versioned API](../../../docs/ssa/guides/ssa-krishnaswami-b387.md).
The invariant, its preservation and the counterexample here are Silmaril
extensions. The scheduler proof follows Krishnaswami's
`lean/SSA/RA/Forward.lean`.

The snapshot claim is false. The execution claim holds from a closed,
return-safe start with current owned memory and a compatible frame.
Import [`Silmaril.SSA.RAVLock.Thms`](Thms.lean). Names below are in
`SSA.RAV.Lock`.

| Question | Checked result |
| --- | --- |
| Is `RInv` enough? | `rinv_insufficient` constructs a safe standard-machine annotation with empty memory and one free lock. Its whole owner sees 0 where the lock publishes 1. This annotation need not be reachable. |
| Must the views of fraction holders collectively cover the publication? | `Backed` gives the stronger existential `Carrier` for every free lock. One running or ended thread, stopped child or stored lock invariant has both a positive fraction and a dominating view. Thus any common upper bound on holder views dominates the publication. |
| Can an execution lose the holder? | `tracked_init`, `Tracked.forward`, `Tracked.reaches` construct and preserve it. Split needs no identity for fractions. Both destinations inherit the view. Join and acquire take a supremum. Detach can drop a stopped part only when empty. |
| What does a whole owner learn? | `Tracked.whole` and `Backed.whole` exclude every other slot by separation. `Backed.acquire_view` gives equality of the thread view before and after acquire. |

The one-step theorem requires the new names to avoid the annotation's
known names. The finite-prefix theorem needs no such hypothesis on the
run. Its annotation is existential and its endpoint may be renamed.
It does not say that every annotation of that endpoint is backed.
A following release may publish a **larger** lock view. Equality of the
acquirer's views alone is no equality of raw final lock tables.

[Executable client](../../../tests/ssa/RAVLock.lean)

```sh
lake build --wfail +Silmaril.SSA.RAVLock.Thms
lake env leanchecker --fresh Silmaril.SSA.RAVLock.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RAVLock.lean
```
