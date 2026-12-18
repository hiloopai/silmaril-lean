# The first collection of a loop round

[Neel Krishnaswami][notice] proposes splitting a marked run before
the observer first takes a result of the round. See *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, revision
`b8884ccbb1015da71537e83bd9d5c1c0ff11c642`, the batching discussion
(f) and the prefix in part 6. [StagePrefix][api] gives independent
Silmaril proofs using his lazy observer, [gate][gate], [prefix
laws][keepLaw] and [split forward relation][split].

Two events matter. A thread **returns** by a pool step, putting a result
in the outbox. An observer **collects** by a move, removing that result.
The gate can block a feedback collection even after the return step.
An exit can be collected with the gate shut.

## Where to cut an infinite run

Use [`first_collection`][first] on a gated lazy pool. Start in the rest
layer at `LzSt.start` with the flag false. Supply an infinite run with
infinitely many marked moves in this **gated** system. The continuation
`d` for the comparison observer is arbitrary.

* There can be infinitely many marked moves without a collection. This
  behavior is also possible beside the liberal observer that resumes
  with `d`, with the rest pool empty.
* Alternatively, there is a finite collection-free prefix leading to
  a move that takes a result. Its target admits infinitely many marked
  moves, both with and without the gate. The prefix projects to the
  comparison observer. The theorem returns a lazy continuation
  and a pool move with the same ID, result, part and token, along
  with the fits, freshness of the made set and the post-move
  reservation `D ∪ B ∪ supp whole.1`. The known and made sets of this
  continuation coincide.

For feedback, either the gate exception `ok` holds immediately **before**
collection, or a marked move occurs strictly earlier. The theorem
exhibits that mark and the paths on both sides of it, in the gated
prefix and in the projection. With `ok := fun _ => False`, feedback
always has such a prefix. The collection itself can be marked only
when the auxiliary predicate `F` holds at the underlying observer.
An initial observer in `F` supplies no earlier marked move by itself.

These alternatives concern existence. They can both hold at the same
start. They do not choose a unique schedule or require the loop thread
to run when an observer marks.

### What survives the prefix?

[`before`][defs] restricts only observer moves. [`out_changed`][cut]
proves that the round outbox loses a key exactly for a continuation
label. Steps can still put results there. `first_reach` cuts finite
runs. For `first_inf`, if no first collection leaves a marked suffix,
every finite advance to a mark with a marked suffix stays in `before`.
That supplies the next move for the coinduction. `before_sim` forgets
the restriction.

[`step`, `move` and `take`][move] connect these tests to the actual
lazy and pool transitions. The first two keep the rest empty and
preserve each mark. The last recovers matching witnesses from the
gated move. [`reach`, `inf` and `marked`][runs] use these transitions
to project the prefix and locate a mark.

Apply [`keep`][keep] on the very same prefix to transport `PreStart`.
It needs W1, `NoInvent`, persistent actions, a named observer and
separation of the shown heap's support from the old observer's free
names. At a liberal entry, `PreStart.free_of_part` gives this last
condition. It persists on steps and follows again from the shown part
after a move. If supplied initially, `PreOut` and the stronger
`StageLink.Apart` each persist. The cut and projection themselves
require none of these preservation premises.

For the false auxiliary marking and the stage result relation, the
feedback branch gives the move data and the marked suffix used by
[StageLink][link]. The reachable-state guards on that suffix and the
other hypotheses of `StageLink.feedback` remain to be supplied.

## Can a matching block take feedback too early?

The [split stage obligation][stage] supplies a move with the same
Boolean mark followed by zero or more unmarked observer moves. The
mark does not identify the kind of collection. Use both endpoint
relations and their agreement on the renaming.

[`key_survives`][response] proves that for every key in the real
source outbox, its image under the **source** permutation survives
at the lazy endpoint exactly when the key survives at the real
endpoint. The source support clause puts each key and its image among
the respective known names. The two permutations therefore agree on that
key. The round
outboxes correspond under renaming and `Sum.map id τ`, which preserves
the distinction between exit and feedback. Thus `feedback_survives`
equates the two tests for retaining every pending feedback key. It
needs no injectivity of `τ`.

This endpoint argument works for a block of **moves** since the round
outbox can only shrink and surviving entries keep their values. The
[gate criterion][criterion] tests the old flag, the exception or survival
of all feedback keys. A mark on a feedback collection cannot authorize
that same move. [`gate_response`][response] proves that if the real
move passes a gate with no exception, the given lazy response passes
the same gate from the same flag, including its entire unmarked tail.
The proof uses only the weak fields of `SSA.Vf590ad4c.SC.Pool.FwdAt`.
It does not identify the first lazy label with the real label.

The result still needs a real move that passes the gate.
[StageBatch][batch] supplies a strictly gated infinite marked run
for every sufficiently large positive batch. It starts with a
**single original loop thread**, its ID in the reservation, W1,
soundness at the original start and an infinite marked run there.
The bound can depend on the input. This leaves open how to preserve
a prescribed infinite schedule or select a batch without those
hypotheses. StagePrefix does not derive safety from validity,
construct a tree-valued reader, absorb the observer or prove the
full stage, `LinkOk` or unrestricted `Unif`.

When the principal stays active on marked infinite suffixes,
[StageForward](stage-forward.md) applies the gate argument to
sufficiently large batches with a guarded simulation.
[Singleton entry](stage-entry.md) matches guarded moves from an
empty real rest pool.

## Concrete checks

The clients reuse the StageLink fixtures for Krishnaswami's standard
heap. A [live thread][live] returns feedback with the gate shut. A
[marked quiet move][heap] then opens the gate. The observer can keep
marking without collecting, or collect and continue marking. There
are no other round threads in this example. With a different auxiliary
marking, [an initially marked collection][initial] passes a shut gate
exactly when the exception applies. A [split response][example] checks
the strong endpoint relation on a pending feedback and a marked quiet
move with empty tail.

## Reproduce

```lean
module
import Silmaril.SSA.StagePrefix.Thms

#check SSA.Pool.StagePrefix.first_collection
#check SSA.Pool.StagePrefix.keep
#check SSA.Pool.StagePrefix.gate_move_iff
#check SSA.Pool.StagePrefix.gate_response
```

Run the [StageLink client build][link] first. Then run the following
from the repository root.

```sh
set -eu
make check CHECK_TARGETS="+Silmaril.SSA.StagePrefix.Thms +Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms +Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdStart.Thms"
out=.lake/build/lib/lean/tests/ssa/stage-prefix
mkdir -p "$out"
for c in Heap Initial Response Round Replay; do
  lake env lean -DwarningAsError=true -o "$out/$c.olean" "tests/ssa/stage-prefix/$c.lean"
done
lake env lean -DwarningAsError=true tests/ssa/stage-prefix/Audit.lean
lake env leanchecker --fresh 'tests.ssa.«stage-prefix».Replay'
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/StagePrefix/Thms.lean
[gate]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolLoopCong2/Defs.lean
[keepLaw]: ../../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazyPreKeep/Thms.lean
[split]: ../krishnaswami-split-s3.md
[stage]: ../../../../Silmaril/SSA/KrishnaswamiSplitS3/Thread/PoolLazyS4/Defs.lean
[first]: ../../../../Silmaril/SSA/StagePrefix/Stage/Thms.lean
[defs]: ../../../../Silmaril/SSA/StagePrefix/Defs.lean
[cut]: ../../../../Silmaril/SSA/StagePrefix/First/Thms.lean
[move]: ../../../../Silmaril/SSA/StagePrefix/Move/Thms.lean
[runs]: ../../../../Silmaril/SSA/StagePrefix/Runs/Thms.lean
[keep]: ../../../../Silmaril/SSA/StagePrefix/Keep/Thms.lean
[link]: stage-link.md
[batch]: stage-batch.md
[response]: ../../../../Silmaril/SSA/StagePrefix/Split/Thms.lean
[criterion]: ../../../../Silmaril/SSA/StagePrefix/Gate/Thms.lean
[live]: ../../../../tests/ssa/stage-prefix/Round.lean
[heap]: ../../../../tests/ssa/stage-prefix/Heap.lean
[initial]: ../../../../tests/ssa/stage-prefix/Initial.lean
[example]: ../../../../tests/ssa/stage-prefix/Response.lean
