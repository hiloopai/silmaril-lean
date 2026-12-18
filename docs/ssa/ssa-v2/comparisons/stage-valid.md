# Validity across a loop feedback

A valid round can have live children when its principal returns. Once the
lazy observer collects that result, **every reachable state of the remaining
round has an empty outbox and safe model actions**. This supplies both
suffix premises of [StageLink][link]. Soundness alone supplies only the
action premise.

These independent proofs use [Neel Krishnaswami’s][notice] SC pool and
address his stage proposal in *ssa-v2*, `notes/concurrent/refinement.md`
§4.15 at `b8884ccbb1015da71537e83bd9d5c1c0ff11c642`.

## From the start to the next stage

Use the [public header][api] and the names in `SSA.Pool.StageValid`.

| Point in the run | Inputs and checked conclusion |
| --- | --- |
| [Entry][entry] | `entries` takes [`UnifHypR`][unif], `sd ⊆ D`, a state supported by `D` in the original invariant with its part, a base observer named on `D`, and a marking preserved by permutations fixing `D`. Supply one lazy [`Start`][start] and a fitting original singleton. The four [`Entries`][defs] fields retain the actual liberal state, including its free names. |
| [Collection][collection] | `cont_fits` proves that a matching pool move preserves the whole, transferring the optional run token to the observer. `whole_subset` shows that the whole heap’s support is already in `D`. Given `PreStart`, fit, the lazy continuation, the pool move and `Disjoint B D`, `cont_move` constructs an unmarked system move. |
| [Suffix][collection] | `suffix` adds state validity at the pending result. It identifies the principal, gives postcondition membership at the **pre-move** reservation and proves `Gone` and both suffix premises. It works for exits and feedback, arbitrary result relations, markings and posts. |
| [Feedback][feedback] | `feedback` takes state validity at an earlier lazy state and a path to the pending feedback. It proves the public invariant at `D`, all the StageLink conclusions, and `Entries` at each enlarged reservation. One observer and reservation are chosen **before** the arbitrary finite avoidance set. |

To use a [run-valid][runs] public body directly, specialize `H.hc'` at its
supported input in the public invariant. Apply `ValidRuns.valid` with
`H.hW`, inclusion of the body's reservation in the start reservation,
`Start`, `stopOk_empty` and fit. Then use `Valid.reach` for the prefix.
`Start` names the observer, its state, the table, ID, part and any run
token. At a singleton, `pre.known.start` supplies it. This route requires
an actual path in the **same lazy system**.

For just the two suffix obligations, pass the last conjunct of
`suffix (valid.reach path) pre fit cont mv fresh` to
`StageLink.feedback` or `StageLink.link_inf`. The suffix theorem itself needs neither
`UnifHypR` nor W1 once state validity is supplied. The combined
`StageValid.feedback` takes `UnifHypR` to **renew** validity.

The reason the outbox stays empty is [`OkAt.out`][runs]. Every result
must belong to the principal. At collection the ID is reserved, already
absent from the live pool, and erased from the outbox. Krishnaswami’s
[`Gone.reach` and `Valid.noOut`][gone] exclude later results, even from
new descendants. `sound_safeActs` uses absence of local faults, which
excludes a failed model action on the acting thread’s own part.

At re-entry, `Entries.real` uses `H.hc` beside `Env.goOn`.
`Entries.mapped` uses [`H.valid_rmap`][finite] beside the lazy observer.
`Entries.publicRound` uses `H.hτJ` and `H.hc'` there.
`Entries.loop` uses `H.valid_dagger` beside the liberal observer.
The three rounds use their respective invariant on feedback and allow
any exit. All four have the empty stop postcondition. The observer
support and singleton fit transfer across trees and result types.

## What liberal soundness can justify

The real **round** above and the **merged pool** beside the base observer
are different systems. For the latter, [`joined_fault_iff`][lib] proves
an exact test at a supplied [`LibJoinF`][sim] pair. The renamed merge has a local fault if and only if the
outside pool or the old pool has one. The proof uses W1 and equivariance of machine and semantics.
Token separation preserves each thread’s run token. Supported trees
allow a fault to be transported through unequal reservations.

`liberal_sound` uses the author’s finite simulation to pull soundness of
the merge back to the outside pool and exclude old-thread faults along
all liberal paths. It also takes persistence, locality, `NoInvent`,
`TokNamed` and naming of the base observer. For **real validity** at a
matched endpoint, start from a valid real state and use `Valid.reach`
on the path returned by `libJoinF_reach`.

| Standard SC heap client | Witness |
| --- | --- |
| [Fork][fork] and [feedback][client] | Thread 0 forks 1, returns its handle and is collected with stand-in 2. On one suffix, thread 1 allocates a cell holding 7, reaches bottom, and the observer marks quiet moves forever. `validFeedback` obtains the next entries without supplying suffix safety. |
| [Soundness control][sound] | Change the child to a return. The singleton start is sound, but after collection one child step refills the empty outbox. No return postcondition gives nonstopping run validity. |
| [Liberal controls][controls] | `fromValidStart` obtains a matched valid real endpoint from an empty wrapper. In `validOutsideFaultInside`, a valid outside singleton is related to a merge with an old thread at stop without a token. The merge already faults. This second pair is supplied, with no claim of reachability from a valid real start. |

## Limits and reproduction

`feedback` still takes the supported underlying invariant, `sd ⊆ G`,
the [backward laws][back] including the equivariant value reader and
ownership laws, `PreStart`, `Apart`, pre-move fit, the matching
continuation and move, freshness and a marked infinite suffix.
The auxiliary marking is constantly false. Neither validity nor
collection supplies infinite marks. The result gives no body comparison,
marked public loop, progress to collection, absorption into `LibJoinF`,
full `LinkOk` or unrestricted uniformity.

```lean
module
import Silmaril.SSA.StageValid.Thms

#check SSA.Pool.StageValid.entries
#check SSA.Pool.StageValid.suffix
#check SSA.Pool.StageValid.feedback
#check SSA.Pool.StageValid.joined_fault_iff
```

Run the [scoped build, clients, ownership and axiom audit and fresh kernel replay][check]
from the repository root.

```sh
bash tests/ssa/stage-valid/check.sh
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[link]: stage-link.md
[api]: ../../../../Silmaril/SSA/StageValid/Thms.lean
[entry]: ../../../../Silmaril/SSA/StageValid/Entry/Thms.lean
[defs]: ../../../../Silmaril/SSA/StageValid/Defs.lean
[collection]: ../../../../Silmaril/SSA/StageValid/Collection/Thms.lean
[feedback]: ../../../../Silmaril/SSA/StageValid/Feedback/Thms.lean
[lib]: ../../../../Silmaril/SSA/StageValid/Liberal/Thms.lean
[sim]: ../krishnaswami-liberal-sound.md
[start]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolEnv/Defs.lean
[unif]: ../../../../Silmaril/SSA/KrishnaswamiUnifRuns/Thread/PoolUnifRuns/Defs.lean
[finite]: ../../../../Silmaril/SSA/KrishnaswamiUnifRuns/Thread/PoolUnifRuns/Finite/Thms.lean
[runs]: ../../../../Silmaril/SSA/KrishnaswamiValidity/Thread/PoolValid/Defs.lean
[gone]: ../../../../Silmaril/SSA/KrishnaswamiLoopRuns/Thread/PoolLoopCong4/Thms.lean
[back]: ../../../../Silmaril/SSA/KrishnaswamiLazyBackOk/Thread/PoolLazyBack/Defs.lean
[fork]: ../../../../tests/ssa/stage-valid/Fork.lean
[client]: ../../../../tests/ssa/stage-valid/Feedback.lean
[sound]: ../../../../tests/ssa/stage-valid/Sound.lean
[controls]: ../../../../tests/ssa/stage-valid/Liberal.lean
[check]: ../../../../tests/ssa/stage-valid/check.sh
