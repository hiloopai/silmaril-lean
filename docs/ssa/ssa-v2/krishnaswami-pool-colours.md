# Which round contains a live thread?

**A child can stay in the round that forked it after the parent
enters the next round.** The parent can even be ready to return in
the whole pool while absent from every round's live threads.

[Neel Krishnaswami][notice] formalized these *colours* in *ssa-v2*,
`lean/SSA/SC/Thread/PoolColours.lean`, revision
`e274cab7fdcc7258dbd1e2fc2fb546ba56e51269`. See
`notes/concurrent/refinement.md` §4.15, “The colours”, eighth pass
on uniformity. Krishnaswami credits model assistance with the
proofs of his statements. This release preserves the source
definitions and proofs. Silmaril supplies the [split API][thms],
[standard-heap example][client] and [comparison][checker].

## The invariant

A [round reading](krishnaswami-pool-rounds.md) has a start and a
current endpoint. `SSA.SC.Pool.Rd` abbreviates that pair.
`Rounds` relates each reading in an ordered list to a whole pool.
The additional [predicate `Colours t u L`][defs] says

- `last` excludes the loop root `t` from all but the last reading.
- `apart` makes the live thread domains of different readings disjoint.
- `cover` places each live thread of `u` in a reading, with one
  possible exception. The root may be at `ret y` in `u`.

`Colours.mem_pool` proves the reverse inclusion from `Rounds`
alone. With both predicates, `Colours.no_ret` rules out a thread
at `ret` in an earlier reading. A colour is a position in the list.
This partition concerns live thread IDs. It places no disjointness
requirement on the sets of known names.

## Using the transitions

| Author API | Premises and conclusion |
| --- | --- |
| `Colours.init` | Use the premises of `Rounds.init`, including loop-pool soundness, named start and first-body run validity. The singleton reading is exactly at its start. |
| `Colours.step` | Supply both predicates, W1, a fit to the whole resource `z`, a thread step by `s`, freshness of the made names `B`, and no `ret` for `s` in the last reading. Each start stays. Where `s` is live, the reading has a step with the same `B`, learnt names `N` and `z`, and the same resuming environment. Elsewhere the live pool stays equal and the resuming environment acts by `BsThr`. |
| `Colours.move` | Supply both predicates, initial fit, a matching environment and pool move, final fit and freshness. The live pools and starts stay equal. Each `BsEnv` move preserves the acceptance flag. Its label is the original label or quiet for a continuation that takes a result from the pool beside the reading. The reading's own label is related by `LRel NoRes`. |
| `Colours.snoc` | Given feedback in the **last** reading, use the machine, support, mark and stop-token laws of `Rounds.snoc` and validity for every supported feedback pair in the post at any enlarged name set. Finish that reading and append the next one at its start. |
| `Colours.fin` | Given an exit in the last reading, finish it and expose the live whole-pool root at `ret y`. This theorem needs neither the initialization laws nor validity of another body. |

Both ordinary transitions give a `List.Forall₂` correspondence,
position by position. Both boundary theorems keep the whole state
fixed. `RoundAt.ret_cont` exhibits the reading's two transitions
`W3r.a` and `W3r.b`. The first puts the result in the reading's
outbox. The second transfers the continuation, resource and token
to the pool beside that reading. Publishing a whole-pool result is
a separate step.

The [proofs][proofs] use `rsplit_step_data` and `rsplit_move_data`
to retain transition witnesses. `Rounds.of_tr` and `Rounds.of_move`
accept any list of valid readings at the destination.
`Step.eq_ret`, `Step.pool_val_of_ne` and six list lemmas are also
available under `SSA.SC.Pool`.

This completes the colour invariant of (S0) with data for finite
cuts (S1). The step theorem requires the last-reading guard.
There is no assertion that every sequence of feedback boundaries
finishes. At this pin Krishnaswami identifies a problem with a
proposed renaming in the return to the original environment.
A child can allocate a location late, when the intended replacement
name is already known. This challenges that proof step. It neither
proves nor refutes [pool uniformity](current.md#uniformity-and-loop-simulation).
The release leaves the `Unif` premise in place.
For the subsequent proof that prepares the last reading before a step,
see [finite advances and the liberal environment](krishnaswami-pool-liberal.md).

## A fork across a boundary

```lean
module
import Silmaril.SSA.KrishnaswamiPoolColours.Thms

#check SSA.SC.Pool.Colours.step
#check SSA.SC.Pool.Colours.move
#check SSA.SC.Pool.Colours.snoc
#check SSA.SC.Pool.Colours.fin
```

The [runnable client][client] proves five unconditional statements in
`SSA.Std.PoolColoursClient` using the standard SC heap and a
stationary observer. `forkStep` creates fresh child 1.
`afterFork` locates both threads in round one. `splitColours` keeps
child 1 there and moves parent 0 with its handle to round two.
`finished` removes the parent from both readings.
`published` steps the whole pool, puts unit and the handle in the
outbox, and proves equality of both starts and both live pools
across that step. The child remains live. This schedule ends before
any join or child stop.

## Source and checks

The [inventory](delta-pool-colours.tsv) records the six paths
changed since the immediate parent `cca8a962`. The Lean tree at the
pin is `3f295325cf082636c3854d910d7cd2001bd55807`.
All 126 imported SSA files are unchanged from `488dd80e`.
The intervening total-mode changes are outside this closure.

Add the twelve identity prefixes in the [name overlay](pool-colours-names.tsv)
after the [rounds overlay](pool-rounds-names.tsv). The older
`RoundAt` and `Rounds` prefixes already cover their new lemmas.
For `Step`, the new overlay overrides only the two lemma names.
The type itself keeps its historical name `SSA.Pool.Step`.

The [checker][checker] restores the dependency and proof names,
then compares the 22 author declarations with their section variables
and proof scripts. The [Lean audit][audit] checks unique owners,
exports and all 20 proof forwarders. It compares 27 signatures,
including universes and binder kinds, the value of `Rd`, three
projections and the recursor equation. Lean 4.34.0 uses
`Finset.instUnion` and `Union.union` where the pinned nightly uses
`Finset.instMax` and `Max.max`. The export compares both underlying
definition values and the constructor and auxiliary proof types.

```sh
m=Silmaril.SSA.KrishnaswamiPoolColours.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms \
  +Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms +Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms \
  +Silmaril.SSA.Krishnaswami.Conc.Term.Thms +Silmaril.SSA.Krishnaswami.Conc.Thread.Thms \
  +Silmaril.SSA.Krishnaswami.Conc.Subst.Thms +Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms \
  +Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms \
  +Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork.Thms \
  +Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode.Thms"
for n in PoolRounds PoolColours; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "tests/ssa/krishnaswami/$n.lean"
done
python3 tests/ssa/krishnaswami/check_pool_colours.py
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 1 KrishnaswamiPoolColours
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

The default comparison uses fingerprints of the author scripts and
export. For a direct comparison, set `SSA_V2` to the absolute path
of a local checkout at the pin with the parent and rounds revisions
available. Run `lake build +SSA.SC.Thread.PoolColours` in its
`lean/` directory, then run
`python3 tests/ssa/krishnaswami/check_pool_colours.py "$SSA_V2"`
from Silmaril. This also checks the Git delta, file digests,
unchanged dependencies, build inputs and the two exports byte for byte
after the documented name changes.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../Silmaril/SSA/KrishnaswamiPoolColours/Thread/PoolColours/Defs.lean
[thms]: ../../../Silmaril/SSA/KrishnaswamiPoolColours/Thread/PoolColours/Thms.lean
[proofs]: ../../../Silmaril/Proofs/SSA/KrishnaswamiPoolColours/Thread/PoolColours.lean
[client]: ../../../tests/ssa/krishnaswami/PoolColours.lean
[checker]: ../../../tests/ssa/krishnaswami/check_pool_colours.py
[audit]: ../../../tests/ssa/krishnaswami/PoolColoursAudit.lean
