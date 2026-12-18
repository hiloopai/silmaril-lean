# From a gated round to the external loop

[**Neel Krishnaswami**][notice] proposes splitting a loop comparison
at the first collection of a round result in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (e)–(h), revision
`b8884ccbb1015da71537e83bd9d5c1c0ff11c642`.
[StageReader][api] gives independent Silmaril proofs of the backward
marked stage and a conditional loop theorem. See [StageLink][link] for
the status of the author's proposed reductions at this pin.

**Main result.** [`loop_inf`][initial] transfers the existence of a run
with infinitely many marked moves from the original loop `c† a` to
the public loop `b† (τ a)` at the same external observer, reservation,
table, thread ID, part and token. It requires [`BatchProgress`][progress].
Neither a thread schedule nor a particular sequence of fresh names is
preserved.

## What remains to prove forward?

The note proposes `StageFwdInfOk` as the forward half of
`stageInfOk_of`. It outlines a comparison via the mapped batch,
`FwdRunOk` and body refinement. The author files defining the stage
predicates are absent at this pin. Silmaril's `BatchProgress` is a
sufficient premise restricted to the boundaries of this coinduction.
Equivalence to the source proposal is unverified.

Fix the root ID, initial reservation and initial **public** external
state. At each externally reachable state, take any larger or equal
reservation and any supported original input in the invariant with
its part. The [boundary record `Next`][next] supplies

* an infinite marked run of the original loop beside the liberal observer,
  and a `LibJoinF` from the public loop beside that same observer to
  the external pool,
* a confined public round with separated IDs, the original `StageOk`
  and the split forward relation at the mapped round,
* [validity][valid] of the real, mapped and public rounds and the
  original loop.

`BatchProgress` asks for **some positive** number of public rounds
with an infinite marked run beside the lazy observer. The gate starts
shut, has no exception, and the auxiliary marking is false. The
reader is `Rs G (Machine.namesPost J₀) c τ`. The batch size may vary
at each boundary.

[StageBatch][batchWork] addresses a different part of this premise.
Apply `StageBatch.eventually_inf` with W1, `next.ready.known.start.id`,
`next.valid.loop.sound` and `next.original`. For every sufficiently
large batch it supplies gated marked behavior of **original** rounds
with the **resuming** observer. The [comparison client][compare]
shows that a transfer at each positive width to the **public** batch
with the **lazy** observer would suffice.
[StagePrefix][prefix] preserves the gate for a matching split response.
The client assumes the comparison. Body equivalence alone does not
ensure that the two observers admit the same marks.

### When the first mark needs an exit

Consider the standard heap with [`demand`][demand] waiting for
thread 0 to return `.num 0`. Start at input `0 : ℕ` with empty
table and part and no token. Take `D = G = {0}`, `sd = ∅`,
`τ = id`, `J₀ = Set.univ` and `J' = Machine.namesPost J₀`.
Both bodies always return `.inl (.num 0)`. Body `EquivRet` holds
at every part and `τ` satisfies `KeepsNames`. The other hypotheses
of `loop_inf` below and the initial `Next` all hold.

The external loops are identical. Collecting their result marks once
and enables marked quiet moves forever. Every positive original batch
also works. The shut gate permits an exit, and the resuming observer
can take the result from the rest pool.

No public lazy batch can make the first mark. With false auxiliary
marking, the liberal observer must leave its initial `wait` state
by a `.cont` move. [`LRel NoRes`][labels] cannot pass that label
through [`Env.rest`][rest]. [`BsEnv.take`][beside] could present
it as quiet, but would remove a present outbox entry. The observer
clause of `Env.rest` requires the entire rest pool to stay unchanged.
Increasing the width cannot help.

This independent argument shows why `BatchProgress` can fail even
when the external conclusion holds. The [StageBatch clients][batchWork]
check demand and resumption. [StageDemand](stage-demand.md) proves
the lazy obstruction and states the precise implication it refutes.
The additional guarded split hypotheses remain untested here.

**A possible weaker premise.** At each reachable `Next` boundary,
allow either a direct proof of external `Inf` there or a positive
public lazy batch as above. In the second case `stage_rounds` gives
external `Inf` or re-entry after a mark. The [coinduction][coind]
can use the first case immediately. Deriving this disjunction from
the proposed forward hypotheses remains open here. The published
`loop_inf` takes the stronger batch premise.

### Other hypotheses

Names are infinite and have decidable equality. The world is a nominal
separation algebra. Formulas, arguments, replies, input and exit types
are nominal. Supply [`UnifHypR`][unif] for `Machine.namesPost J₀`
and the indexed public invariant `J'`, `sd ⊆ G ⊆ D`, support of
`J₀` on `G`, and [`BackHyp`][back] for **identity on the exit type**.
The latter includes W1, persistence, locality, equivariance,
`NoInvent`, the value swap and ownership laws, `TokNamed`, `TokSame`
and a base observer named on `G`. The original input is supported
by `D` and satisfies the invariant with its part. The singleton must
fit and satisfy `Start`. There is no `KeepsNames` or value reader from
feedback to exits.

## What is proved backward?

1. [`initial`][initial] starts `Next` with no old threads.
   [`pre_rounds`][batch] keeps any positive public batch confined by
   extending a support of the first body with `G`. This avoids requiring
   the input to be supported away from unmade stand-ins. `stage_rounds`
   derives batch validity. It pairs the supplied public `LibJoinF`
   with a `BRel` from Krishnaswami's `Tree.rounds_go`, keeping the
   continuation `Tree.go b` at every batch size.
2. [`stage`][stage] cuts the gated lazy run with `first_collection`.
   [`Resumed`][resumed] composes `BRel` and `LibJoinF` through a
   common pool. Finite paths transfer. A true move transfers to a
   **single true external move** because neither rest nor old thread
   steps can count as marks. With no collection, infinite marks transfer
   directly. On exit, both selected trees are literally `ret y`.
3. On feedback the gate gives a mark strictly before collection.
   [`feedback`][feedback] renews `Next` at the external state reached
   by the prefix. [`AfterMark`][after] gives the paths before and
   after the external mark. Fix the observer and enlarged reservation
   before choosing a representative for each finite avoidance set.
   [`Next.external`][coind] includes the finite tail after the mark
   in its coinductive invariant, so repeated re-entry yields infinitely
   many actual marks.

### Why may surviving children change result type?

By [`read_exists_iff`][heads], an empty outbox now suffices to bind
every surviving tree, uniquely. Behavioral transfer uses **emptiness at
every reachable state** of the original lazy suffix, plus fit. A live
return could step and fill the outbox. Hence each live tree is at
bottom or has a corresponding head after binding. [`step`, `move`
and their converses][moves] keep the reservation, observer and Boolean
mark aligned, even if the continuation relation at the new type is
empty. [`Reading`][runs] preserves and reflects infinite marks,
step-only divergence and reachable action safety.

[StageValid][valid] supplies reachable emptiness and safety in the
unchanged system. [`absorb_inf`][absorb] transports them to the read
system and uses the marked run there to choose bindings. [StageAbsorption][abs]
identifies the same read pool and joins the public continuation at
every larger liberal reservation. The join and `BRel` separate both
live and returned IDs from old threads, old results and private entries.
[`restart_of_ids`][restart] needs only inclusion of the read pool's
live IDs in the actual survivors. Here their domains agree exactly.

The equivalences concern the reachable suffix. They do not assert
literal equality of trees under different readers. The full divergence
stage, arbitrary auxiliary markings, unconditional forward transfer,
`LinkOk` and unrestricted `Unif` remain outside these results.

## Run the examples

* [Loop][loopTest] proves the forward premise with batch size two at
  every boundary of a quiet marking observer. The original body exits
  with a name and the public body forks. Quiet marks can repeat without
  scheduling either thread.
* [Feedback][fbTest] instead takes a mark, forks, returns a handle and
  collects feedback. The chosen observer holds the literal bound
  child at ID 1. Both the external mark and re-entry are witnessed.
* [Children][childTest] transfers a real allocation, exposed bottom and
  subsequent marks for every reader. A returning peer in a sound round
  can refill the empty outbox. Binding that peer to bottom introduces
  step-only divergence.

```lean
module
import Silmaril.SSA.StageReader.Thms

#check SSA.Pool.StageReader.Reading.inf_iff
#check SSA.Pool.StageReader.feedback
#check SSA.Pool.StageReader.stage_rounds
#print SSA.Pool.StageReader.BatchProgress
#check SSA.Pool.StageReader.loop_inf
```

Run the [scoped build, clients, transitive axiom and ownership audit,
and fresh kernel replay][check] from the repository root.

```sh
bash tests/ssa/stage-reader/check.sh
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[link]: stage-link.md
[valid]: stage-valid.md
[prefix]: stage-prefix.md
[abs]: stage-absorption.md
[batchWork]: stage-batch.md
[compare]: ../../../../tests/ssa/stage-reader/Comparison.lean
[demand]: ../../../../tests/ssa/stage-batch/Delayed.lean
[labels]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolRel/Defs.lean
[rest]: ../../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazy/Defs.lean
[beside]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolBeside/Defs.lean
[unif]: ../../../../Silmaril/SSA/KrishnaswamiUnifRuns/Thread/PoolUnifRuns/Defs.lean
[back]: ../../../../Silmaril/SSA/KrishnaswamiLazyBackOk/Thread/PoolLazyBack/Defs.lean
[restart]: ../../../../Silmaril/SSA/StageLink/Restart/Thms.lean
[api]: ../../../../Silmaril/SSA/StageReader/Thms.lean
[initial]: ../../../../Silmaril/SSA/StageReader/Initial/Thms.lean
[progress]: ../../../../Silmaril/SSA/StageReader/Progress/Defs.lean
[coind]: ../../../../Silmaril/SSA/StageReader/Progress/Thms.lean
[batch]: ../../../../Silmaril/SSA/StageReader/Batch/Thms.lean
[stage]: ../../../../Silmaril/SSA/StageReader/Stage/Thms.lean
[after]: ../../../../Silmaril/SSA/StageReader/Stage/Defs.lean
[resumed]: ../../../../Silmaril/SSA/StageReader/Resumed/Thms.lean
[feedback]: ../../../../Silmaril/SSA/StageReader/Feedback/Thms.lean
[next]: ../../../../Silmaril/SSA/StageReader/Feedback/Defs.lean
[absorb]: ../../../../Silmaril/SSA/StageReader/Absorb/Thms.lean
[heads]: ../../../../Silmaril/SSA/StageReader/Heads/Thms.lean
[moves]: ../../../../Silmaril/SSA/StageReader/Moves/Thms.lean
[runs]: ../../../../Silmaril/SSA/StageReader/Runs/Thms.lean
[loopTest]: ../../../../tests/ssa/stage-reader/Loop.lean
[fbTest]: ../../../../tests/ssa/stage-reader/Feedback.lean
[childTest]: ../../../../tests/ssa/stage-reader/Children.lean
[check]: ../../../../tests/ssa/stage-reader/check.sh
