# SC pool laws with validity on runs

[**Neel Krishnaswami**][notice] proves ten thread and lock laws, three
read-only laws and a bridge from nominal agreement in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, stage 2, rows 8–9. This page
covers his five `lean/SSA/SC/Thread` files at
`85c8a51549491e30ec0193ed6b5333229ba071b8`.

**The tree laws require validity of both sides on runs.** This lets a
client recover a postcondition that threadwise safety cannot establish.
For example, create a lock protecting `a ↦ −`, destroy it immediately
and return. If the initial part is `a ↦ n`, the returning thread
gets back exactly `a ↦ n`.

## Using the laws

Import the [five modules][root] or their [tree-law header][laws].
The following names are in `SSA.LawRuns.SC.Pool`. The tree comparisons
use the same part `p`, known names `D`, unrestricted return post and
indexed stop post `Sp` on both sides. [`LeR`][order] transfers completed
pools, reachable observer states, autonomous divergence at an observer
state, infinitely many marked moves and possible joint deadlock.
`EquivR` gives both directions. `EquivRet` sets `Sp` to the empty post.

All the comparisons in the table assume W1 (support of a join is the
union of the supports), machine equivariance and equivariance of formula
satisfaction. All but the last row allow arbitrary `Sp`.

| Rule | What the proof needs or preserves |
| --- | --- |
| `LeR.join_join_runs`, `EquivR.join_join_runs` | Swap successive joins. Each order supplies its first handle at a sound start. |
| `EquivR.newlock_destroy_runs` | Create and immediately destroy a fresh lock. The continuation is independent of the fresh name. |
| `EquivR.acquire_release_runs` | Cancel acquire followed by release. Supply a split of `p` containing the **whole unlocked cell**. |
| `EquivR.detach_past_runs` | Move detach past join, detach, newlock, acquire, release or destroy. Excludes fork and stop. |
| `EquivR.detach_fork_runs` | Move detach into the parent branch of fork. The child is unchanged. |
| `EquivR.discard_ro_runs` | Drop an unused read-only segment. Its cut must be unable to diverge on `p.1`. |
| `EquivR.duplicate_ro_runs`, `EquivR.commute_ro_runs` | Reuse a read-only result or swap two read-only segments. Supply support of the binary continuation. Neither law requires termination. |
| `EquivRet.of_agreeNom_runs` | Lift `M.AgreeNom D c c' p.1` between base trees to equivalence of their `Tree.thrF` embeddings. |

The last three rows also require `NoInvent`, no blocking base action
(`M.step a w ≠ some ∅`), and support of the part and input trees in
`D`. The read-only laws require `PersAct` for each action and
[`RoSeg`][ro] for each moved segment. Under every compatible frame,
the cut must be fault-free and agree nominally with divergence or a
return. Every segment end must be an exit.

## Where the ownership facts come from

* `LeR.of_pools` uses W1 and both validity proofs. Compare the
  singleton pools at fitting starts in each observer and name
  extension. The rule supplies knowledge and soundness of both
  pools there. It does not assert that a fitting start exists.
* `Sound.detach_one` takes an actual detach step, then uses absence
  of a thread fault and support at its successor. For a continuation
  other than return or stop it recovers the handle split, a
  handle post admitting only the empty part and one unfolding of safety without the
  handle. The relation *after* that node may be constantly true.
  [`TAct.unframe_hdl`, `db_isim`][detach] and [`dfb_isim`][fork]
  accept any such relation. Precision identifies the part given
  to a lock or child in the two orders. The [threadwise versions][safe]
  still accept full safety and monotonicity of the stop post.
* [`nd_sreach_of`][lock] constructs the two lock steps from precision,
  an owned subpart satisfying the invariant and fit with the observer.
  It restores the table, part and observer state. Known names may
  grow. In the reverse comparison these premises come from fit and
  absence of a fault at newlock.

The four other fork laws (`forkJoin`, `forkFork`, `forkFirst` and
`forkPast`) and the region-level judgment are outside these five
files. For Krishnaswami’s later two-fork law at arbitrary `Sp`, see
the [fork supplement](krishnaswami-fork-runs.md). See Silmaril’s independent [fourteen thread laws][independent]
and [choice and first-segment bridge][choice]. Their declarations in
`SSA.Pool` remain available.

## Worked example and checks

The [standard-heap client][client] proves three facts for every natural
number `n`. For `a ∈ D`, `postOnRuns` transfers the exact part
postcondition of the bare return through `EquivR.validRuns_iff`.
`reachesReturn` exhibits the two steps beside any disjoint idle heap.
`notThreadwise` refutes `SafeDRev` for the **exact** postcondition.
The destroy clause quantifies over every part satisfying `a ↦ −`,
including `a ↦ n + 1`. The client uses threadwise safety with an
unrestricted return post to establish the initial endpoint validity.

```lean
module
import Silmaril.SSA.KrishnaswamiLawRuns.Thms

#check SSA.SC.Pool.EquivR.newlock_destroy_runs
#check SSA.SC.Pool.Sound.detach_one
#check SSA.LawRuns.SC.Pool.dfb_isim
```

The [file hashes](../delta-law-runs.tsv) compare the five files to
`952a19cc2f180390b1094bccffd6788e76e9a6da`. All five changed at
`0112d1bc97a8a7a5c70551d1996129d93e3f6ee1`. The [name table](../law-runs-names.tsv)
lists 13 additions, three weakened premises and five proofs with unchanged
types. The additions and both `EquivR.detach_*` threadwise proofs also
have their source spellings in `SSA.SC.Pool`. Use `SSA.LawRuns.SC.Pool`
for all 21, especially where the [earlier SC aliases][aliases] denote
older proofs. Source `SafeD`, `SafeDF`, `LeS`, `DFRel` and `AheadRel`
use the existing `SafeDRev`, `SafeDFRev`, `LeSRev`, `DFRelD16` and
`AheadRelD16`.

Krishnaswami wrote the library proofs. Silmaril adapted the imports,
names and proof layout and supplied the client and this comparison on
2026-12-17. The pinned `lean/` tree is
`df242e927b98a636b1269843dfd9601def201459`. Run from the repository root.

```sh
s=Silmaril.SSA.Krishnaswami
p=${s}LawRuns.Thms
make check CHECK_TARGETS="+$p +${s}Dec16.Thread.PoolUnbridgeNode.Thms +${s}Runs.Std.ValidNotSafe.Thms +${s}Guarded.Thread.PoolValidSeq.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/LawRuns.lean
lake env leanchecker --fresh "$p"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 5 KrishnaswamiLawRuns
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[root]: ../../../../Silmaril/SSA/KrishnaswamiLawRuns/Thms.lean
[laws]: ../../../../Silmaril/SSA/KrishnaswamiLawRuns/Thread/PoolLawRuns/Thms.lean
[order]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[ro]: ../../../../Silmaril/SSA/Krishnaswami/Thread/TEqRo/Defs.lean
[detach]: ../../../../Silmaril/SSA/KrishnaswamiLawRuns/Thread/PoolLawDetach/Thms.lean
[fork]: ../../../../Silmaril/SSA/KrishnaswamiLawRuns/Thread/PoolLawDetachFork/Thms.lean
[safe]: ../../../../Silmaril/SSA/KrishnaswamiLawRuns/Thread/PoolLawDetachR/Thms.lean
[lock]: ../../../../Silmaril/SSA/KrishnaswamiLawRuns/Thread/PoolLawNewlock/Thms.lean
[aliases]: ../../../../Silmaril/SSA/KrishnaswamiMessage/SC/Defs.lean
[independent]: run-cong-thread-laws.md
[choice]: run-cong-choice.md
[client]: ../../../../tests/ssa/krishnaswami/LawRuns.lean
