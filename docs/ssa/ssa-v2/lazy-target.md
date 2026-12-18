# Constructing the initial target for a lazy SC run

The source has just passed a result to the lazy observer. The observer
can resume a thread with a stand-in for a name that will be disclosed
later. Which tree should the target run now, and where should the
other source threads go?

For any list of bindings predicted at that point, rename the resumed
pool by the list, give it the source table, and move the source peers
into the liberal observer alongside its old threads. Under the entry
conditions below, the [constructed target][api] satisfies `LzBackT`
and fits **the same whole resource** as the source.

[Neel Krishnaswami][notice] proposes this construction in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, sixth reading item 8 and
fourteenth pass at `1e82f20eee2c7bb50d592d0b1e80aaf1c300166f`.
Silmaril's independent proofs (2026-12-17) use his
[backward relation][relation] from `lean/SSA/SC/Thread/PoolLazyBack.lean`
at `4648594c6300d96144a76f874f32d20dd76526cc`, his binding and
transition lemmas, and the [stabilization theorem][prediction].
The results apply to the standard heap and to the other nominal
separation algebras in his interface.

```lean
module
import Silmaril.SSA.LazyTarget.Thms

open SSA.V4648594c.SC.Pool.Entry

#check AtEntry
#check resume
#check of_move
#check of_known
#check target
#check target_of_seq
#check related_of_known
```

## From the first continuation to a target

Let `o` be the old liberal state, `x` the lazy rest state and `σ`
the source pool after the handoff. The [entry facts][defs] require
an empty rest table, outbox, parked part, private set and binding
list. The rest slots compose with the part shown by `o` to give
`x.prod`. Both that part and `x.prod` have support in
`x.seen ∖ x.wait`. This restriction does **not** apply to the
resumed trees.

| Theorem | What the caller supplies | What follows |
| --- | --- | --- |
| `resume` | A continuation permission at `LzSt.start`. The remembered set supports the old displayed part and avoids the made set. | Ordinary successor, same old observer, entry facts, and all remembered and learned names seen. |
| `of_move` | A system move at that start changing the outbox. The remembered set supports the displayed part and is included in the prior domain. | The move must take a result. System freshness gives the separation used by `resume`. |
| `of_known` | Such a move with `Known` before it and the entire prior domain remembered. | Entry facts and coverage of the **new** domain by `seen`, including the names of the whole heap. |
| `target` | Entry facts, empty source outbox, source fit, old observer product, separation described below, and `PrAt bs x`. | The target for this particular `bs`, with its exact domain, free set and fitting whole. |
| `target_of_seq` | A transition sequence of `bkSys` starting in an ordinary state with empty ghost, empty outboxes throughout, entry facts, old product and separation. | A stabilized list predicting every index and an initial target for it. The first transition supplies fit. |

For a reachable collection from a valid round,
[validity across feedback](comparisons/stage-valid.md) proves that the
source outbox stays empty and model actions stay safe throughout the
suffix, even with live children.

The [run proof][run] does not need infinitely many marks, safe
actions or the two simulation propositions. The stage can use
`target` even when a different theorem chooses its list.

## Where the resources go

Write `U` for the second coordinates of `bs`, `ρ = bdPerm bs`
and `D` for the post-handoff source domain. The target domain
is `D ∪ U`. Its pool is `(ρ • x.pool).withTbl σ.toTbl`. The
new liberal state's free set is exactly `o.free ∪ (U ∖ D)`.

The [construction][proof] splits each product into thread and
run-token slots with the rest slot, and table and outbox slots.
The permutation fixes both supported parts. This proves the
heap clause for every compatible frame, even when the permutation
changes a tree. The old observer keeps its table, outbox and state
of the underlying environment. Each incoming peer keeps its part
and maps its result through `fz`. The old and incoming rest slots
are joined. The old private tokens are restored in the internal
product and hidden again in the displayed part.

The old and incoming **thread IDs** must be disjoint. The tokens
in the incoming threads and rest slot, and the keys of `σ.tok`,
must avoid `o.priv`. Disjointness of the two run-token maps
follows from composition of the exclusive tokens. The table and
whole stay unchanged, so their agreement and table goodness carry
over.

For a known first handoff, `related_of_known` uses `BackInvAt`
at index zero to supply the old product, ID separation and thread
token separation. Agreement and `libPrivApart` exclude private
handles and lock cells in the source rest slot. **Two extra
premises remain**. Both `σ.tok.dom` and the run-token keys
`σ.rest.2.2.2.dom` must avoid `o.priv`. Then `U` is disjoint
from `D`, the new free set is `o.free ∪ U`, and the author's
full `LzBack` holds at index zero.

The [clients][clients] show two uses. At a liberal start the old
threads and private set are empty. No invariant or peer restriction
is needed for the target. For the full relation, it suffices that
run-token IDs are live, no live ID is private to the old observer,
and the rest slot has no run tokens.

For a standard pool reached from a one-thread configuration with
no result pending, [conservation of run tokens](lazy-stop-origin.md)
discharges both extra premises from separation of live thread IDs
and the old observer's private keys.

## A fitting handoff with peers

In [`peerJoin`][example] the observer starts with old thread 5.
A system move takes thread 6's result from the outbox. The resumed
tree returns a fresh name `w`. Source peer 7 stays in the pool.
Joining the [stopped thread][cache] discloses 4 and records
`[(w, 4)]`. After the unmarked move out of the middle state,
marked quiet moves continue indefinitely. In the constructed target
thread 6 returns **name 4**, old thread 5 still returns **name 5**,
and peer 7 returns **number 7** through `fz`.

Here 4 is already known to the source and initially unseen by the
observer. This tests `target_of_seq` with a remembered subset.
It does not instantiate the stronger `of_known` premise. The
first outbox and stopped table are supplied. The test proves fit
and the actual handoff and subsequent transitions, without claiming
reachability of that outbox from a single-thread `Start`.

## What remains open

The note revisions through `acc83fbe422fbbfd473dd95b4902e70a8811e6bc`
propose further source invariants and repairs to transition cases.
Their Lean tree still uses the relation at `4648594c`. This proof
constructs an initial state of that relation. It does not show
that every round produces the required source products and separation,
that the recipient satisfies `Start`, or that it matches a specific
state reached in (S5). Initial fit does not establish any of those
facts. General preservation (`BackInvOk`), both matching obligations
(`BackStepOk`, `BackMoveOk`), partial equivariance, divergence
and pool uniformity (`Unif`) are outside this result.

## Reproduce

```bash
set -eu
t=tests/ssa/lazy-target
m=Silmaril.SSA.LazyTarget.Thms
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "$t"/*.lean | sort -u | xargs)
other="+Silmaril.SSA.KrishnaswamiPoolLazyInv.Thms +Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thms +Silmaril.SSA.KrishnaswamiPoolLazyBack.Thms"
make check CHECK_TARGETS="$deps $other"
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  mkdir -p "$tmp/$t"
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  for n in Clients Example; do
    lake env lean -DautoImplicit=false -DwarningAsError=true -o "$tmp/$t/$n.olean" "$t/$n.lean"
  done
  lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Replay.lean"
)
node tests/ssa/krishnaswami/check_docs.cjs
```

The [joint replay][replay] checks both import orders, the owners and
private references of all six theorems, and the transitive kernel
dependencies of the proofs and examples. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[relation]: krishnaswami-pool-lazy-inv.md
[prediction]: lazy-prophecy.md
[defs]: ../../../Silmaril/SSA/LazyTarget/Defs.lean
[api]: ../../../Silmaril/SSA/LazyTarget/Thms.lean
[proof]: ../../../Silmaril/Proofs/SSA/LazyTarget/Construction.lean
[run]: ../../../Silmaril/Proofs/SSA/LazyTarget/Run.lean
[clients]: ../../../tests/ssa/lazy-target/Clients.lean
[example]: ../../../tests/ssa/lazy-target/Example.lean
[cache]: ../../../Silmaril/SSA/RoundNames/CachedName/Thms.lean
[replay]: ../../../tests/ssa/lazy-target/Replay.lean
