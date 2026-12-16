# Frame, fork and live stops at 865fa836

[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md)
proves **frame for a principal that cannot stop** and **fork with
both return and stop guarantees** in *ssa-v2* at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
Both are partial triples on runs of the sequentially consistent (SC)
pool. Neither requires a proof of nodewise safety.

## What does the union of two pools guarantee?

Krishnaswami’s `Both` follows two readings of the same pool. Each
reading treats some threads as part of the observer. No thread or
result can be on the observer side in both readings. The predicates
on the two active sides can differ, so the fork proof can track a
parent that may return and a child that must leave its part at stop
if it finishes.

Silmaril’s independent [`FreeQ.union` and `FreeQ.of_cover`](no-fault.md)
also rule out faults. They test an outbox post for each thread id,
including results already present. With `only t Post`, only the
principal `t` may have a result. What about its part at a live stop?

Use [`SSA.Refinement.PrincipalStops`][api] for the exact comparison.
Fix the pool state and observer. At each knowledge set `K`,
`partsAt` collects the parts held by `t` at a reachable stop node,
before any step deposits the part. The empty run counts.

- `okAt_iff` identifies Krishnaswami’s `Pool.OkAt` along these runs
  with `FreeQ (only t Post)` and the inclusions `partsAt … K ⊆ Sp K`.
- `initial_token` bounds every such part by the original run token
  if the id was known initially and the runs are fault-free.
  By `okAt_iff_of_token`, it suffices that this token’s meaning lies
  in the stop post at every larger knowledge set. An absent token
  rules out a live stop altogether.
- `okAt_iff_univ` needs no knowledge premise. An unrestricted stop
  post makes the two checks equivalent at this state.

These are independent Silmaril proofs. They need neither monotonicity
nor the support law W1. Keep the state fixed when using them.
In a tree triple, changing `Sp` can change the eligible starts.
For two different programs see [transfer of stop guarantees](stop-transfer.md).
Even equality with the joint deadlock test can hide how many names
are known when the principal stops.

[api]: ../../../../Silmaril/SSA/Refinement/PrincipalStops/Thms.lean
