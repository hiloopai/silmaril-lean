# Reaching a bottom thread in the liberal observer

A finite run beside the SC lazy observer can end with a thread at `⊥`.
Under the conditions below, the rest beside the liberal observer can
reach a state with that **same thread ID and resource at `⊥` in the
observer's inner pool**. The target system's own bottom test inspects
the outer pool and can still be false.

[Neel Krishnaswami][notice] proposes this finite case of (S6) as
`back_reach` in *ssa-v2*, `notes/concurrent/refinement.md` §4.15
at `710257e12e8dac0ef061768bb347ce4983dafd56` (lines 5365–5368,
5444 and 5460). He records it as absent from Lean at that pin.
The following [theorems][api] and [proofs][proof] are independent
Silmaril work using [his SC simulation][counting].
For the later author theorem, see [the comparison of the two finite proofs](krishnaswami-unif-forward.md#two-finite-proofs).

```lean
module
import Silmaril.SSA.LazyReach.Thms

open SSA.Pool.LazyReach

#check Path.of_reach
#check shown_of_reach
#check simulate
#check bot_slot
#check back_reach
#check back_reach_start
```

## Pick the initial target

| What you have | Use | What you get |
| --- | --- | --- |
| Initial knowledge and invariant, any initial ghost | `simulate` | One final ghost and invariant. Every list admissible at the end works at the start. For each list, every related initial target can reach a related endpoint. |
| The same premises, with a bottom thread at the end | `back_reach` | The endpoint's binding list works at the start. Every initial target related at this list reaches a related state with inner bottom. |
| Krishnaswami's `BackStart`, a marking preserved by permutations fixing `G`, and a bottom thread at the end | `back_reach_start` | A constructed, known, related target at the empty initial ghost, its free set, and a run to a related endpoint with inner bottom. |

All three take the author's model laws `BackHyp` and these run conditions.

- On **one** finite path, the source pool outbox is empty at every
  state, including both endpoints. `SafeActs M` holds before each
  transition. [`Path`][defs] allows zero transitions. Use
  `Path.of_reach` if you already have the two conditions at every
  reachable state.
- At the endpoint the displayed tokens match the stored tokens
  (`ShownAt`). At an ordinary state `Sum.inl x` this is reflexivity.
  At a middle state `Sum.inr (x, g)` it requires `g.2 = x.shown.2`.

The marking `F` may be false everywhere. For `back_reach_start`, let
`B` be the set of second components of the endpoint's list. The
constructed target knows `D ∪ B`, and its free set is
`x.env.free ∪ (B \ D)`. The [client `fromRenamedRest`][clients]
uses `back_reach` with the author's `BackStart.target_ok` to specify
the renamed rest and obtain `LibOk` initially. This stronger choice of
target requires the initial source thread IDs to be disjoint from the
old pool's outbox IDs. The [standard heap theorem][standard] supplies
`BackHyp` given a named base observer and an equivariant result map.

## Why the endpoint suffices

A pool step leaves the observer unchanged. The only observer move
from a middle state is quiet and requires equal tokens. Consequently
`shown_of_reach` carries token agreement back to every earlier state.

The proof of `simulate` inducts on the last transition of the path.
It lifts that transition to the author's system with a ghost recording
private names, and propagates the source invariant forward. An empty
outbox excludes continuation. The binding rule then carries the **same
prediction list** back through the transition. The induction hypothesis
applies to the prefix at that list. Krishnaswami's `backStepOk` and
`backMoveOk` extend the related target run by zero or one transitions.
A target move matching a source pool step can always be unmarked.

For `back_reach`, take the bindings already made. No future bindings
remain to predict, and the invariant's `bdWait` field proves the
remaining condition on the list. The inner pool gives old threads
priority in a lookup. The invariant's `libThr` excludes an old thread
at the source ID. Mapping the source result with `Tree.bind` preserves
`⊥`, so `bot_slot` recovers the exact slot.

## What the examples test

The [standard-heap clients][examples] discharge the model and entry
premises. In `freshLock`, thread 3 creates lock 4 and reaches `⊥`.
Neither the source pool nor the target inner pool starts at bottom.
The reached target has inner bottom while `(sys M sem tgt).bot` is
false. In `predictedLock` the same source step works with the unused
prediction `[(1, 2)]`. The target initially has 2 free and ends with
the key to lock 4 at thread 3.

`returnRejected` rules out every empty-outbox path to the endpoint of
an actual return. `mismatchPersists` starts at a directly constructed
middle state with unequal tokens. It makes no claim that a valid entry
can reach that state.

This result leaves open how the stage supplies the entry, path and
endpoint conditions. It proves neither autonomous divergence of the
outer pool nor a merge into the original system. The full `divAt`
stage and `Unif` require further arguments.

## Reproduce

Run from the Silmaril root in Bash. The [audit][replay] checks the
public owners and hidden proof references, rejects unsafe and partial
dependencies, and replays the dependency closure in an empty kernel in
both import orders. Only identical generated theorems of earlier
definitions may repeat.

```bash
set -eu
m=Silmaril.SSA.LazyReach.Thms
t=tests/ssa/lazy-reach
clients=(tests/ssa/lazy-back-start/Examples.lean
         tests/ssa/unif-counting/{Clients,Examples}.lean "$t"/{Clients,Examples}.lean)
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" | sort -u | xargs)
make check CHECK_TARGETS="+$m $deps"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 LazyReach
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  for f in "${clients[@]}"; do
    mkdir -p "$tmp/$(dirname "$f")"
    lake env lean -DautoImplicit=false -DwarningAsError=true -o "$tmp/${f%.lean}.olean" "$f"
  done
  lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Replay.lean"
)
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[counting]: krishnaswami-unif-counting.md
[standard]: standard-lazy-back.md#applying-the-standard-model
[defs]: ../../../Silmaril/SSA/LazyReach/Defs.lean
[api]: ../../../Silmaril/SSA/LazyReach/Thms.lean
[proof]: ../../../Silmaril/Proofs/SSA/LazyReach/Finite.lean
[clients]: ../../../tests/ssa/lazy-reach/Clients.lean
[examples]: ../../../tests/ssa/lazy-reach/Examples.lean
[replay]: ../../../tests/ssa/lazy-reach/Replay.lean
