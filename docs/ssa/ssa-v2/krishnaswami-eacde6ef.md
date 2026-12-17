# When does an infinite liberal run give divergence in the original pool?

At `e4af7af9`, [Neel Krishnaswami][notice] proves how to merge two
pools running beside a liberal observer into one running beside the
original observer. Silmaril’s [Lean client][client] uses his merge
to recover divergence at a specified observer state. **The recipient
must be able to reach the merge point.** Full standard loop uniformity
remains open.

Use [`Silmaril.SSA.KrishnaswamiEacde6ef.Thms`][root] to include
Krishnaswami’s [correction to partial equivariance][pe]. This
edition retains the [guarded merge import][fifth], the
[preceding four inventories][mid] and all earlier imports.
The [113-rule soundness theorems][soundness] keep their hypotheses.

## Choose the infinite-run theorem

An old thread can move inside the liberal observer. After merging,
that move becomes a pool step. The receiving system can therefore
count progress differently. Krishnaswami’s [guarded merge][merge]
uses `LibJoinF` in `SSA.Ve4af7af9.SC.Pool`.

| What the liberal system admits | What the original system admits |
| --- | --- |
| Autonomous divergence `Div` | `Div` by `libJoinF_div`. The witness can reach bottom or keep stepping. |
| Infinitely many pool steps or marked moves counted together | `live.Inf` by `libJoinF_live_inf`. |
| Infinitely many marked moves with the old-thread marking constantly false | Ordinary `Inf` by `libJoinF_inf`. All marks come from the base observer. |
| Infinitely many marked moves with a marking preserved by permutations fixing the permanent names | `markSys.Inf` by Silmaril’s `mergeMarks`. Inherited moves retain their marks. A marked old-thread move gives a step at a marked observer state. |

All four rows assume a related pair of states and the world law W1,
machine equivariance, no invention, `PersAct` and `LocalAct` for each action,
equivariance of the formula interpretation, `TokNamed` and
a named observer. Krishnaswami’s `libJoinF_start` constructs
a related pair at a fitting, known start with no old threads.
The permanent names must be among the reserved names there.

### Recover the exact state

Silmaril’s `mergedDivAt` takes the world, machine and formula
hypotheses above. Let `E` be the original observer, `D` the
initial reservation, `G` the permanent names and `q₀` the
desired final state.

1. Start at `Known E D σ q` with `D ⊆ G`. Define `H` as the
   orbit of `q₀` under permutations fixing `D`. For `E.halt H`,
   mark a state exactly when its halt bit is set and it belongs
   to that orbit. Knowledge and inclusion give the required naming
   and permutation laws.
2. Supply `LibJoinF` for this observer and a run of the original
   system from `(D, σ, q)` to the joined state with the halt bit
   erased. Either value of the bit at the merge point is allowed.
3. Supply **ordinary** `Inf` beside the liberal wrapper of this
   halt observer. Counting every pool step would also allow progress
   before the halt.

The conclusion is `DivAt M sem E D σ q q₀`. Krishnaswami’s
`Sys.mark_inf_cases` gives either infinitely many inherited marks
or reachable divergence where the marking holds. The halt observer
never marks its own moves. Once halted, it cannot move, and pool
steps preserve its state. Project the reachable divergence with
`halt_sim`, prepend the recipient prefix and undo the permutation
with `DivAt.rename`. This uses [Krishnaswami’s orbit argument][orbit].

These two client theorems concern existence of runs. They require
neither a safety proof for the recipient nor a proof that all runs
diverge. In the [earlier example][steps], safety along source pool
steps, empty outboxes and exclusion of reachable bottom help construct
ordinary liberal `Inf`. That construction alone supplies neither
`LibJoinF` nor the recipient prefix required here.

## Which merge hypotheses matter?

The [unrestricted observer-move claim fails][failed] even under
`LibJoinX`. Krishnaswami’s `LibJoinF` adds two requirements.

- For a public run token in a fitting merged whole with no thread
  entry in the outside table, stripping private tokens must leave
  every part admitted by its formula unchanged (`loose`).
- Neither pool has a token slot at a thread or result ID of the
  other pool (`tokApart`).

His proof handles old-thread moves and inherited moves, including
result collection. A finite path transfers by `libJoinF_reach`.
Bottom in either constituent pool gives bottom at the related merged
state by `libJoinF_atBot`.

[Silmaril’s independent analysis](../../../tests/ssa/guarded-liberal-join/README.md)
compares three guards for outside steps and inherited moves.
For those branches it suffices that any admitted part stripping
to the empty part was already empty. Detach can break the stronger
formula-support test in an equivariant interpretation admitting only
empty parts. Under **standard** semantics, disjoint token domains
alone fail to match a result take. Neither negative example
establishes failure from a plain start.

## What changed in the forward simulation?

The [revision record][pins] distinguishes six Lean trees from four
intervening notes updates. The first four Lean inventories share
[`Silmaril.SSA.KrishnaswamiC314fd3e.Thms`][mid]. See the
[forward and prefix guide][forward] for Krishnaswami’s declarations.

| Revision | Meaning of the forward relation or new proof | Public names with source locations |
| --- | --- | ---: |
| `9a240ab8` | First `FwdAt` and forward obligations. Preserve the original forms under `SSA.V9a240ab8.SC.Pool`. | 21,212 |
| `c5ae4fbf` | In the phase test, clear the old observer’s free set. Add three separations and revise the heap and move conditions. Prove entry and both tight-observer simulations. | 21,230 |
| `5da8f37b` | Prove finite backward reachability with any initial ghost and with the empty ghost. | 21,232 |
| `c314fd3e` | Prove conditional preservation of `PreStart` and separation of running IDs from old results (`PreOut`). | 21,239 |
| `e4af7af9` | Compare both displayed heaps with their table slots included. Allow a private lock cell or a parked token in the dirty-lock test. Restrict the name-separation test on a take to `TakesOut`. Prove the revised entry and guarded merge. | 21,312 |
| `eacde6ef` | Refute `PEOk` and derive the receipt condition `GivenTakenOk` from `PEOkKn`. The forward relation is unchanged. | 21,337 |

The middle editions use `SSA.Vc314fd3e.SC.Pool` and
`SSA.Vc314fd3e.Sys.Sim.live`. The last two editions retain these
names and put the revised forward obligations under
`SSA.Ve4af7af9.SC.Pool`. The lowercase `fwdStartOk` proves the
corresponding `FwdStartOk` at the two later versions of the relation.
The first edition posed that obligation. Silmaril’s
[`Comparison.originalStart`](../../../Silmaril/SSA/KrishnaswamiUnifForward/Comparison/Thms.lean)
derives the original entry from Krishnaswami’s second entry theorem.
The [`differentPhases` example](../../../tests/ssa/unif-forward/Examples.lean)
separates the two relations on standard-heap states. Reachability
of the separating state from an earlier round is a separate question.

**Finite reachability.** Krishnaswami’s `back_reach_gh` assumes
safety, empty outboxes and token agreement on all reachable source
states. [Silmaril’s independent proof](lazy-reach.md) needs safety
before each transition and empty outboxes along one path, plus token
agreement at the endpoint. It chooses one final ghost for all
admissible lists and related targets. Its `back_reach` preserves
bottom in the **inner** pool. The outer pool need not be at bottom there.

**Tight observers.** Krishnaswami’s `E.tight` reports just the names
made at each move. The original learnt set is existential.
[Silmaril’s independent `E.tightened`](../../../Silmaril/SSA/PoolTight/README.md)
gives both directions for the existence of a marked infinite run
at a known start. Its projection needs only inclusion of made
names among learnt names. Its reverse relation requires and
preserves an additional inclusion between the renamed and original
reservations. The [comparison](krishnaswami-unif-forward.md#two-tight-observer-simulations)
separates the relations on arbitrary states. A standard heap example excludes
literal replay of one sequence.

## Remaining work in refinement §4.15

**Which name must already be known?** At `eacde6ef`,
Krishnaswami [proves `peOk_false`][pe] for every model satisfying
`PEHyp`. A script makes a name `u` unknown at the start. The
renamed script would have to make `u′`, already reserved at
its start. The thread is at bottom and the script has one quiet move.
Krishnaswami’s `PEOkKn` requires `u ∈ D` and support of the tree
by `D`. His `givenTakenOk_of` derives `GivenTakenOk` from that
revised hypothesis. A [standard heap client][heap] supplies all
nine model laws for the negative result.

**Later author results outside these imports.** At
`2d0080c609ab86c94ceec0991a2a93b69b488fdf`,
Krishnaswami proves `peOkKn` and `givenTakenOk`. At
`77bedd6d476ff1e4d0703cf224f424498ba00d88` he uses `peOkKn`
to prove `givenChainOk` for a chain of takes. By then the forward
relation and the step and move obligations have changed. At
`4e6bef02fc7818ad1ba39a0316a1411f8fb6bed8` Krishnaswami
proves the revised continuation case `FwdMoveContOk`.

In §4.15, seventeenth pass, part 2(i) of the notes at
`829451161427c3fb918b19013d09fedb7e80e20b`, Krishnaswami
describes a problem with the revised move obligations. A rest
thread can give away a held lock cell. Its private table can then
say held while the pool table says free. Marking that copy held in
the displayed part can prevent a matching move. In his subsequent
Lean revision `e2a996fe3f3f08d3454da360d261b7ca5561746a`,
Krishnaswami changes `LzSt.shown` to mark only copies free in the
private table. This changes the observer in dependent theorems. The notes
explain why simply forbidding held copies would exclude reachable
states. This is an argument in the manuscript. It gives no Lean
refutation of standard uniformity.

Using that revised observer at
`15c66f83a0031b17f41e3aecef9629df9981d07f`, Krishnaswami
proves the pool-step case `fwdStepOk`. The move reductions
`fwdMoveEnvOk_of` and `fwdMoveThrOk_of` still take two and nine
case hypotheses respectively.

The following questions describe the loop proof at `eacde6ef`.

1. **Across rounds (S4).** Keep private copies intact and account
   for names received at the transition that uses them. The notes
   propose a joint induction on rounds begun by the rest.
   In the later reading, one must also frame a chain of takes
   without changing its labels and recover fit after every take.
2. **Forward simulation (S3).** Prove `FwdStepOk` and `FwdMoveOk`
   for the revised relation, then construct the required runs.
   Its phase condition clears the old free set. The recipient must
   establish the actual `PreStart`, `PreOut` and heap separation
   along its own prefix. `PreStart.step_of_free` requires separation
   of the displayed heap from unused stand-ins.
3. **Resumption and the loop.** Apply `resume_merge` along the run,
   supply the guarded merge and prefix at each stage, and assemble
   successive rounds for the two infinite clauses. The two
   client proofs above start with a related pair.

The [finite label derivability questions](current.md#remaining-proof-questions)
in the original base calculus are unchanged.

## Verify the editions

The [cumulative checks][audit] compare the six inventories in order.
At the last pin they include 3,343 definition values, the two rule
inductives and their 226 constructors, and 415 additional dependencies.
The import exposes 3,348 theorem headers from 123 families.
[Redirecting the original forward relation][control] fails at five
declarations. The comparison checks translated expressions up to
definitional equality, with separate [limits][limits] for generated
names and parser descriptors. Kernel replay checks the proofs.
The [owner check][owners] compares every copy of each declaration
used by the new proofs in two import orders. It reports earlier
equations with differing proofs separately.

```bash
m=Silmaril.SSA.KrishnaswamiEacde6ef.Thms
lake build --wfail "+$m" +Silmaril.SSA.KrishnaswamiCurrent.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/cumulative/MarkedMerge.lean
lake env lean --run tests/ssa/cumulative/Closure.lean joint-c314fd3e
lake env lean --run tests/ssa/cumulative/Closure.lean joint-e4af7af9
lake env lean --run tests/ssa/cumulative/Closure.lean joint-eacde6ef
for order in forward reverse; do
  lake env lean --run tests/ssa/cumulative/MergeOwners.lean "$order"
done
lake env leanchecker --fresh "$m"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[client]: ../../../tests/ssa/cumulative/MarkedMerge.lean
[root]: ../../../Silmaril/SSA/KrishnaswamiEacde6ef/Thms.lean
[fifth]: ../../../Silmaril/SSA/KrishnaswamiE4af7af9/Thms.lean
[pe]: krishnaswami-pe-known.md
[heap]: ../../../tests/ssa/pe-known/Heap.lean
[owners]: ../../../tests/ssa/cumulative/README.md#which-copy-of-a-generated-equation-does-a-proof-use
[mid]: ../../../Silmaril/SSA/KrishnaswamiC314fd3e/Thms.lean
[soundness]: krishnaswami-4648594c.md#two-routes-from-an-equation-to-both-schedulers
[merge]: krishnaswami-liberal-sound.md
[forward]: krishnaswami-unif-forward.md
[orbit]: ../../../Silmaril/Proofs/SSA/KrishnaswamiLoopRuns/Thread/PoolLoopCong6.lean
[steps]: krishnaswami-710257e1.md#pool-steps-alone
[failed]: liberal-join-counterexample.md
[pins]: ../../../tests/ssa/cumulative/merge-pins.tsv
[audit]: ../../../tests/ssa/cumulative/README.md
[control]: ../../../tests/ssa/cumulative/README.md#can-the-revised-forward-relation-replace-the-first-one
[limits]: ../../../tests/ssa/cumulative/README.md#limits
