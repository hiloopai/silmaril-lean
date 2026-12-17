# Why equality on SC runs does not preserve lock levels

[**Neel Krishnaswami**][notice] proves the middle of X4 in *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.3 and 9 at
`95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`. A thread owns two
distinct, unlocked, whole lock cells. Both protect exactly the empty
part. Compare the following trees on that part.

```text
acquire a → acquire b → release b → release a → return x
return x
```

**The two trees are equal on runs. If the level of `a` is at most
the level of `b`, only the immediate return admits a threadwise total
triple.** Equal levels already suffice. For an example that actually
finishes on the standard heap, see the [Silmaril client][standard].

## Use the theorem

```lean
module
import Silmaril.SSA.KrishnaswamiPoolTotLevels.Thms

#check SSA.SC.Pool.equivR_not_safeDTot
#check SSA.SC.Pool.EquivR.acquire_acquire_release_release
#check SSA.SC.Pool.not_safeDTot_acquire_acquire
```

The [header][thms] gives the full signature of `equivR_not_safeDTot`.
Supply W1 for the world, `PersAct` for every machine action,
`Equivariant`, `NoInvent` and equivariance of the formula
interpretation. At a fixed part `p`, show that the two lock entries
are `LCell.full false R₁` and `LCell.full false R₂` at distinct
names `a, b ∈ D`. For each formula prove both membership of `emp`
and that every member equals `emp`. The reservation `D` must support
`Tree.ret x`. Finally supply `lvl R₁ ≤ lvl R₂`.

Destructure the result with `obtain ⟨eq, total, no⟩ := …`.

| Field | Conclusion at the same part |
| --- | --- |
| `eq` | [`EquivR`][order] at `D` with arbitrary run stop post `Sp`. Both trees are valid. Both directions compare completed pools, reachable observer states, autonomous divergence, infinitely many marked moves and possible joint deadlock. |
| `total SpT m O` | `SafeDTotRev True` for return at **the original** `D` with the universal return post, any total stop post, ceiling and lockset. |
| `no Q SpT D' m O` | Failure of `SafeDTotRev True` for the four operations with **any** return post, total stop post, reservation, ceiling and lockset. Even changing `D` cannot repair the order. |

The [pool observations][shows] quantify over named, fitting starts at
reservations extending `D`, with a token compatible with the stop
post. They do not record the sequence of internal acquisitions. A
total proof, however, must pass [`Below` at each acquire][total].
Taking `a` inserts `lvl R₁` into the lockset. At `b` the proof
must therefore show `lvl R₂ < lvl R₁`. This explains why threadwise
total safety is not downward closed under run refinement. The
[closed scheduler theorem P1][p1] uses a different conclusion.

## Source and proof index

All ten names retain the prefix `SSA.SC.Pool`. Line numbers refer to
Krishnaswami's `lean/SSA/SC/Thread/PoolTotLevels.lean` at the pin.

| Line | Declaration | Use |
| ---: | --- | --- |
| 51 | `ar2` | Build the four operations with arbitrary continuation. |
| 56 | `heldAt` | Replace one lock entry by the whole held cell. |
| 64 | `not_safeDTot_acquire_acquire` | Exclude a total triple for any continuation after the two takes. Only the first invariant must admit `emp`. No machine laws or name-support proofs are needed. |
| 87 | `precise_of_emp` | Derive precision from the condition that every member is empty. |
| 92 | `safeD_acquire_release` | Preserve partial safety around a continuation with universal return post and empty stop post. |
| 112 | `safeD_release_ret` | Establish partial safety of the outer release and return. |
| 123 | `validRuns_acquire_op` | Give the single acquisition the exact return part `heldAt p a R₁`. |
| 146 | `EquivR.acquire_acquire_release_release` | Cancel the inner acquire/release pair at that part, lift through the first node in both directions, then cancel the outer pair. No inequality on levels is needed. |
| 205 | `equivR_not_safeDTot` | Combine equality, total safety of return and failure on the other side. |
| 230 | `exists_two_cells` | Overwrite two distinct entries, preserving the base world. This gives a part without a fitting-start claim. |

[Definitions][defs] and [statements][thms] share the earlier pool API.
The [proof module][proofs] uses Krishnaswami's
[acquire/release law][law] and [node congruence][node]. His
`Machine.SafeD` and `Machine.SafeDTot` are `SSA.Machine.SafeDRev`
and `SSA.Machine.SafeDTotRev` here. The same `Rev` suffix appears on
`safeD_acquire`, `safeD_release`, `safeD_ret` and `safeDTot_ret`
in the proofs. The [original predicates][history] predate the
precision requirement at release. Earlier imports and proofs are unchanged.

The [file hashes](../delta-pool-levels.tsv) cover the changes from
`63e9a0d7f722db5903860cc7a6fef1b6679a1658`. The only other Lean
change is the import added to `lean/SSA/SC.lean`. The [Silmaril
umbrella][root] exports this topic alone. The source module's Git
blob is `b2fe0ccdc5c0a4734843c85f05881d3df7a83246`.

## Independent clients and limits

Silmaril adapted the imports and proof layout and wrote two clients.

- [`decreases`][local] derives strict decrease from total safety of
  two successive takes. It leaves the second formula's meaning and
  the continuation arbitrary.
- [`standardX4`][standard] uses [the standard SC heap][heap] with
  natural-number names and formulas `⟨.emp, lo⟩`, `⟨.emp, hi⟩`
  for **every** `lo ≤ hi`. It constructs a named start at thread
  0 with free locks 1 and 2, an empty observer part and no stop
  token. Two applications of `TAct.newlock` establish that the
  table fits the owned part. [`LeRet.exists_end`][end] gives a
  completed run beside the still observer with the same table and
  the original part in the outbox.

The table construction supplies initial data. Neither tree executes
`newlock` or `destroy`. Krishnaswami sketches a larger region with
two fresh allocations and two destructions in §3.3. This port establishes
the four-node tree result, with no syntactic region derivation, general
result about nonempty protected resources, or fairness claim.

## Reproduce

From the repository root with the pinned toolchain and dependencies, run

```sh
p=Silmaril.SSA.KrishnaswamiPoolTotLevels.Thms
s=Silmaril.SSA.KrishnaswamiDesignations.Std
c=Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
e=Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms
make check CHECK_TARGETS="+$p +$s.HeapAlongSteps.Thms +$s.Thr.Thms +$c +$e"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/PoolTotDecrease.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/PoolTotLevels.lean
lake env leanchecker --fresh "$p"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 1 KrishnaswamiPoolTotLevels
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md#lock-levels-and-equality-on-sc-runs
[root]: ../../../../Silmaril/SSA/KrishnaswamiPoolTotLevels/Thms.lean
[defs]: ../../../../Silmaril/SSA/KrishnaswamiPoolTotLevels/Thread/PoolTotLevels/Defs.lean
[thms]: ../../../../Silmaril/SSA/KrishnaswamiPoolTotLevels/Thread/PoolTotLevels/Thms.lean
[proofs]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiPoolTotLevels/Thread/PoolTotLevels.lean
[order]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[shows]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolEnv/Defs.lean
[total]: ../../../../Silmaril/SSA/KrishnaswamiRevised/Thread/PartsTot/Defs.lean
[history]: ../../guides/ssa-krishnaswami-revised.md#release-safety-and-thread-equality
[law]: ../../../../Silmaril/SSA/KrishnaswamiLawRuns/Thread/PoolLawRuns/Thms.lean
[node]: ../../../../Silmaril/SSA/KrishnaswamiBindRuns/Thread/PoolLeRCongRuns/Thms.lean
[p1]: total-runs.md
[local]: ../../../../tests/ssa/krishnaswami/PoolTotDecrease.lean
[standard]: ../../../../tests/ssa/krishnaswami/PoolTotLevels.lean
[heap]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Std/Thr/Thms.lean
[end]: ../../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffREnd/Thms.lean
