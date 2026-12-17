# Nonblocking acquisition of a whole lock

[**Neel Krishnaswami**][notice] proves the whole-share rule in
*ssa-v2*, `notes/concurrent/invariant-safety.md` §§7.3 and 7.10 (L15).
At revision `990f4482dfe327f5a27021e26ae4f34469b577f9` (17 December
2026), import the [generator header][api]. The new theorems use
the existing [inductive run effects](krishnaswami-det-runs.md) in
`SSA.V4b3f8f5b`.

| Author theorem | How to use it |
| --- | --- |
| `Ref.effAtR_thrNodeOf` | Supply a supported continuation, segment safety of the bare operation for a post that guarantees the continuation’s nonblocking effect, and a proof that run validity of the bare operation implies its nonblocking predicate. The stop post is empty. The conclusion includes the return effect check for the whole node. |
| `Ref.effAtR_thrNode` | The [existing theorem][old] excludes fork, stop, join and acquire. Krishnaswami now obtains it from the general rule using `Pool.NbR.thrOp`. The [client][client] checks the new proof against the old one at the same type. |
| `SC.CEffRegR.acquire1` | Supply continuation effects at the held lock, its invariant, the observation with the level inserted, and the frame. The unheld lock must have share **1**. The conclusion promises `Fx.nbOnly.both δ`, so nonblocking is inherited only if the continuation promises it. |

All three use machine equivariance, no invention of names, the world
support law W1 and local actions. The [proof][proof] obtains
nonblocking of the bare acquire from `Pool.NbR.acquireFull`.
It preserves the frame and enlarges the reservation by the support of
the invariant resource. No global prohibition on blocked base steps,
determinacy law or termination hypothesis is needed.

The [step 2 release](krishnaswami-step2.md) applies this generator to
typed standard judgements and states the guards for segment effects.

## A boundary you can test

For the [standard heap example][heap], the program acquires a lock and
returns unit. The client applies `acquire1` to the return and proves
that the program has the nonblocking effect **if and only if** its
share is 1. For every positive smaller share, a stationary observer
can hold the complement. The exclusion of smaller shares uses Silmaril’s
[earlier comparison][share] and [effect equivalence][bridge].
The theorem concerns this precondition and exit. It gives no
termination guarantee and introduces no new syntax or derivation rule.

```lean
module
import Silmaril.SSA.KrishnaswamiClosedRuns.Conc.EffOrderGen.Thms

#check SSA.V4b3f8f5b.Ref.effAtR_thrNodeOf
#check SSA.V4b3f8f5b.SC.CEffRegR.acquire1
```

## Source comparison

The increment to `lean/SSA/SC/Conc/EffOrderGen.lean` originated at
`a7a37055ef5da069b6b796600e7369fc396dcac7`. Its SHA-256 at
`990f4482` is `42c8811d6c5206a6d47b279b41b2fce3e0cd7063077a72aebcfae79abf2a4b21`.
The two added names above use the same prefix as the term predicates.
The previous [generator declarations](det-runs-names.tsv) keep their
identities, including the specialized node rule. Silmaril supplies
the header and proof split, the specialization check and the share
comparison.

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiClosedRuns.Conc.EffOrderGen.Thms \
  +Silmaril.SSA.KrishnaswamiDetRuns.Compatibility.Thms \
  +Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms
lake env lean -DwarningAsError=true tests/ssa/krishnaswami/AcquireFull.lean
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiClosedRuns.Conc.EffOrderGen.Thms
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiClosedRuns/Conc/EffOrderGen/Thms.lean
[proof]: ../../../Silmaril/Proofs/SSA/KrishnaswamiClosedRuns/Conc/EffOrderGen.lean
[old]: ../../../Silmaril/SSA/KrishnaswamiDetRuns/Conc/EffOrderGen/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/AcquireFull.lean
[heap]: ../../../Silmaril/SSA/RunEffects/Heap/Defs.lean
[share]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Compatibility/Thms.lean
[bridge]: ../../../Silmaril/SSA/KrishnaswamiDetRuns/Compatibility/Thms.lean
