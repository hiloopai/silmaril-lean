# Reading finite rounds of an SC loop

**A finite run of the loop preserves a reading of every recorded round,
with the same starts in the same order.** At feedback, the returned
state and resource can start another round at the very same pool state.

[Neel Krishnaswami][notice] defined and proved these results in
*ssa-v2*, `lean/SSA/SC/Thread/PoolRounds.lean`, at
`488dd80e56e92af0a1f7b2bed52e6e11b609dd8e`. See
`notes/concurrent/refinement.md` §4.15, (S0) and (S1) in the seventh
pass on uniformity. Silmaril supplies the split [definitions][defs],
[theorem header][thms], [proof module][proofs], [client][client] and
source comparison.

## What a reading records

Import [`Silmaril.SSA.KrishnaswamiPoolRounds.Thms`][api]. All new
names are in `SSA.SC.Pool`. The machine and pool predicates come
from earlier public headers. In particular, `SSA.Pool.Cfg.sansD16`
is the source's `Cfg.sans`.

For a body `c : A → Tree … (Y ⊕ A)`, `inl y` exits and `inr x`
feeds back. The whole loop runs beside environment `E`. A reading
runs a single body beside `E.resume M sem (Tree.go c) F`, which
holds the remaining threads and can continue the loop.

| Author API | What to supply and what follows |
| --- | --- |
| `RStart`, `RoundAt` | The start records the known names, table, input, part, token and remaining environment state. A reading proves start, support and fit, finite reachability from that start, validity for the round and stop posts, and the relation `FRelOf` to the whole pool. |
| `RoundAt.tr`, `RoundAt.reach'`, `RoundAt.known` | Under world support law W1, a transition or finite reach of the whole pool admits a new reading at the same start. The reading's names are known. The prime distinguishes `reach'` from the record field `reach`. |
| `RoundAt.ret` | If the whole state is known and the reading's live root is at `ret (inr x)`, the whole root is at `dagger c x` with the same part. The name sets agree, the pair belongs to the round post and the known names support `x`. |
| `RoundAt.init`, `Rounds.init` | Supply W1, persistent actions, machine equivariance and no invention, equivariant formula semantics, support for the body, invariance of the marks under permutations fixing the support, and token compatibility. Starting the list also requires a named start, soundness of the loop pool and run validity of the first body. The result is a singleton. |
| `Rounds.tr`, `Rounds.reach` | With W1, the list of starts `L.map Prod.fst` stays equal. `list_choose` selects new readings pointwise. Known names, soundness and the token condition on the live root persist. |
| `Rounds.snoc` | With the initialization laws, require validity of the next body for **every** supported feedback pair in the post at an enlarged name set. Any recorded reading at feedback can supply the next input and part. One entry is appended using the current name set. |

No `KeepsNames` premise is needed. These are the readings of (S0)
and the finite cut (S1). The conclusion of `Rounds.reach` fixes the
starts and allows new endpoints. It records no sequence of moves.
The list need not exhaust the loop's threads or assign each to a
unique round (the proposed *colours* of S0). Constructing a single
infinite history or comparing two loops requires further arguments.
[Pool uniformity](current.md#uniformity-and-loop-simulation)
(`Unif`) remains an explicit premise wherever required at this pin.

For the later thread-membership invariant and the two transitions at
a round boundary, see [SC pool colours](krishnaswami-pool-colours.md).

## A pool that actually returns

```lean
module
import Silmaril.SSA.KrishnaswamiPoolRounds.Thms

#check SSA.SC.Pool.RoundAt.reach'
#check SSA.SC.Pool.RoundAt.ret
#check SSA.SC.Pool.Rounds.init
#check SSA.SC.Pool.Rounds.snoc
#check SSA.SC.Pool.Rounds.reach
```

The [client][client] uses the standard heap, empty resources and a
stationary observer. In `SSA.Std.PoolRoundsClient`, `feedback`
constructs a singleton and appends a second, distinct input at the
same state. `publish` takes the root's return step.
`publishedReadings` proves that both starts survive and unit is in
the outbox. All three theorems are unconditional.

## Source and checks

The [inventory](delta-pool-rounds.tsv) records SHA-256 digests across
the three increments. Starting at `f103e7f4`, `c9b457c7` changes
only `notes/concurrent/lean.md`. At `febd0daa`, the proposed readings
are in `refinement.md` only. All three have Lean tree
`101f87d7a25ec8ca583e84a8331f8a26674ff4df`. At `488dd80e` the tree
is `9ef83af161d683b2b2eb8bf1a3b3334f06bf8c44`. The module, its SC
umbrella import and the generated layout are the entire Lean delta.

The headerless [name overlay](pool-rounds-names.tsv) gives four
identity prefixes. Add them to the cumulative name table for this
revision so they take precedence over the `SSA.SC.Pool → SSA.Pool`
fallback. No earlier name changes owner.

The [checker][checker] compares the 13 declaration scripts after
restoring proof and dependency names and removing comments. The
[Lean audit][audit] checks unique owners, exports and nine proof
forwarders. Its two-toolchain export compares 37 signatures including
constructors and recursors, all six data and twelve proof projections,
and the three recursor equations. It retains universes, implicitness
and parameter names, and ignores local names and metadata inside
expressions. The ten theorem proofs are checked by script comparison
and kernel replay.

```sh
m=Silmaril.SSA.KrishnaswamiPoolRounds.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms \
  +Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms +Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms \
  +Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms +Silmaril.SSA.KrishnaswamiPoolScript.Thms \
  +Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms +Silmaril.SSA.RoundSidesCut.Thms"
for n in PoolRounds PoolScript; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "tests/ssa/krishnaswami/$n.lean"
done
python3 tests/ssa/krishnaswami/check_pool_rounds.py
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 1 KrishnaswamiPoolRounds
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

By default the checker uses fingerprints of the author scripts and
Lean 4.34.0 export. To repeat the two-toolchain comparison, set
`SSA_V2` to an absolute path to a local checkout at the pin with all
four Git objects. Build `lake build +SSA.SC.Thread.PoolRounds` in
its `lean/` directory, then run
`python3 tests/ssa/krishnaswami/check_pool_rounds.py "$SSA_V2"` from
Silmaril. This checks the commit chain, changed paths, digests,
126 SSA source modules and build configuration before comparing the
two exports directly.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiPoolRounds/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiPoolRounds/Thread/PoolRounds/Defs.lean
[thms]: ../../../Silmaril/SSA/KrishnaswamiPoolRounds/Thread/PoolRounds/Thms.lean
[proofs]: ../../../Silmaril/Proofs/SSA/KrishnaswamiPoolRounds/Thread/PoolRounds.lean
[client]: ../../../tests/ssa/krishnaswami/PoolRounds.lean
[checker]: ../../../tests/ssa/krishnaswami/check_pool_rounds.py
[audit]: ../../../tests/ssa/krishnaswami/PoolRoundsAudit.lean
