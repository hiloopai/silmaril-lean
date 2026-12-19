# Loop conversion with attached workers

An original loop can post feedback while a worker is still running
and the parent still owns its handle. If the surviving workers have
only well-founded trees of base operations leading to stop, the
multi-outcome loop comparison holds. Workers can deposit nonempty
parts in the thread table.

[Neel Krishnaswami][notice] proposed the loop simulation in *SSA-v2*,
`notes/concurrent/ghost.md`, case (c), lines 237–283 and 315–331 at
`40205948d21147ae5b2b42aff969102051e0c930`. He authored the standard
pool, the label judgments and the [base scheduling result][advance].
The [model guide][model] and [source references][papers] identify the
historical statements. The notice records the notes revision
`1eabe0e321b0c303a8405ad3c13431e4d40012a0` and the identical Lean
tree in the [pinned edition][edition].

The attached stop, worker criterion, comparison and examples below are
independent Silmaril extensions of the [detached][detached] and
[batch][batch] proofs. They are semantic results on the designated SC
heap. They use no equation table or syntactic derivation.

## Using the comparison

In `SSA.LoopConversion.SilentTransfer`, keep the four partial
`CValidLab` premises for the common exit `e`, original round `t`,
converted round `u` and conversion `h`. The preconditions on the
two loop heads are `J` and `J'`. Require `Labels.Private h` and
`Terminates J h`. These check the local syntax, stability of the
base actions and absence of autonomous divergence on admitted heaps.
Total validity of the private conversion implies termination.

Write `a ≤ b` for [`Labels.Ordered J a b`][order]. The left term
of `ssubst` runs first. `Labels.edge h` converts feedback and
preserves exits.

| Round hypothesis | [SC theorem][api] | Conclusion |
| --- | --- | --- |
| `t.ssubst (Labels.edge h) ≤ h.ssubst u` | `backward_of_stopping` | `.fix e t ≤ h.ssubst (.fix e u)` |
| Two-way `UniformDer.Square` | `simulation_of_stopping` | `CEqLab` between those loops |

Both rows require [`StoppingBatches`][defs] for `t.den γ` at every
environment `γ` and obligation `o`, with invariant `postD J γ o`.
For each admitted, named, fitting singleton start and each lower
bound, there must be a length at least that large such that **every**
reachable state with a right result in the root's outbox satisfies
`StoppingWorkers`. Every live pool worker must satisfy
[`BaseToStop`][base]. Its thread-table entry is unrestricted.
The test imposes no condition on left exits, observer peers, the
converted body or the exit label. It does not require feedback to occur.

- `DetachedBatches.stopping` admits the previous sufficient test.
- [`StoppingBatches.of_forks`][forks] works at every length if each
  original round tree satisfies [`StoppingForks`][trees]. A set of
  trees closed under taking immediate subtrees witnesses this property.
  At each child edge of a fork, the subtree must satisfy `BaseToStop`.
  This permits an unbounded parent, joins, locks and delayed detach.
  The parent and worker roles persist across interleavings. At a posted
  return, fit excludes the root ID from the live pool.

The comparison covers final pools, reachable observer states,
subsequent autonomous divergence, infinitely many marks on one
execution, and joint deadlock. The [other order][direction] already
allows arbitrary workers. The square compares the entire conversion,
including all its outcomes.

The optional [RA header][ra] uses the [non-atomic bridge][bridge].
`backward_ra_of_stopping` gives `FillLe` for any `RAV.Over` the
standard machine. Use `loop_fillings` for the run typings.
`simulation_ra_of_stopping` gives an open equation at run-typed
holes. Closing it requires equivariance and nonblocking. At a closing
test the owned part must be current in the initial history. Only
erased outcomes are compared. The result gives no atomic equation
or equality of raw histories or binder sequences.

## Moving a stop earlier

1. At an attached stop, [`stop_marks`][api] takes a real internal
   step. It needs a fitting whole whose heap names are reserved, the
   reserved worker ID, a matching run token and running entry, and a
   worker part in the stop formula. It deposits the part in the table
   and drops the worker and its token. The reservation is unchanged.
2. The [simulation][schedule] carries the delayed worker until its
   stop. A join on its running entry is impossible. An observer cannot
   have the worker's exclusive run token. A racing detach implies
   that every part of the formula is empty. The early side can detach
   the stopped entry and continue by the detached-stop argument.
   Upon the delayed stop the configurations agree, so a later user
   of that key survives. The reverse implication prefixes the actual
   stop to a marked run.
3. [`finish_workers`][api] starts with a known, good, infinitely
   marked configuration satisfying `StoppingWorkers`.
   [The proof][finish] chooses a base successor preserving infinitely
   many marks, inducts on the worker tree and then on the number of
   workers. It produces a **finite internal path** to an empty live
   pool with the same observer state and entire outbox. The reservation,
   table and rest can change.
4. The [batch proof][lift] extends the marked prefix to this later cut.
   It can now choose a conversion outcome for the remaining test and
   match a complete endpoint. The choice can depend on the test.

Here `Inf` means there exists **one** execution with infinitely many
observer marks. Scheduling a worker early preserves that possibility.
The proof does not presume fairness, specify a fair scheduler, or
assert that all executions or all fair executions terminate.

## Testing the boundary

In the [loop client][client], a private coin flip writes 0 or 1 and
selects feedback or exit. On feedback the parent forks two workers.
It keeps the first handle and detaches the second worker. The converted
round performs two extra stores that restore 0. The raw trees differ.
At length `m > 0`, `withPeers` posts a right result with `2*m` live
workers and an attached entry. Thus `failsDetached` excludes even
the start-dependent choice of arbitrarily large lengths. `repeated`
joins consecutive heads of one original execution. At every link, a
fresh detached ID can disappear from the next conversion's parameter
and part. The attached handle stays in the part.

In the [scheduling client][stoptest], a worker deposits a cell at
address 0 containing 7. The parent can then join and recover it.
The raw observer requires reuse of that worker ID for its first mark.
This deliberate reuse of a reserved name is outside the named loop
test. A separate empty-deposit test compares the configurations
resulting from both orders of detach and stop.

The [named observer][marks] counts actual quiet marks. `markedCut`
finishes the mixed pool above after a mark, preserving the outbox
and an infinitely marked suffix. The same file tests a different
round tree with a forever-flipping child. At **every** positive
batch length there is a reachable, known, good right return and a
mark. The suffix can alternate a worker step and a mark indefinitely.
Every reachable continuation has live pool domain `{4}` and admits
another internal step.

This tree satisfies Krishnaswami's [`Tree.ChildStops`][child], which
excludes returns below fork-child edges. It refutes the implication
from that property, partial safety and infinitely many marks to the
existence of an empty live endpoint. It also refutes `StoppingBatches`
at the example's invariant. It supplies no separating square or pair
of loops. The general multi-outcome comparison with arbitrary workers
and the extension to conversions with only semantic silence remain
open here.

## Reproduce

Use the repository pins. Compile the earlier fixtures before the
new clients. Only tests use `import all` to reuse private fixtures.

```sh
m=Silmaril.SSA.LoopConversion.SilentTransfer
lake build --wfail "+$m.Stopping.Forks.Thms" "+$m.Stopping.RA.Thms" \
  "+$m.Detached.Immediate.Thms" "+$m.Detached.RA.Thms" "+$m.Multiple.Thms" \
  +Silmaril.SSA.LoopConversion.Alternatives.Thms +Silmaril.SSA.LoopConversion.Reset.Thms \
  +Silmaril.SSA.Refinement.UniformReserve.Fork.Thms \
  +Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruFlip.Thms \
  +Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruLoop.Thms \
  +Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEJA.Thms
t=tests/ssa/loop-conversion
mkdir -p ".lake/build/lib/lean/$t"
for c in SingleOutcome MultipleOutcomes Directional Detached DetachedStop Stopping AttachedStop StoppingMarks; do
  lake env lean -DautoImplicit=false -DwarningAsError=true \
    -o ".lake/build/lib/lean/$t/$c.olean" "$t/$c.lean" || exit 1
done
lake env leanchecker --fresh "$m.Stopping.Forks.Thms"
lake env leanchecker --fresh "$m.Stopping.RA.Thms"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[model]: ../current-model.md
[papers]: ../papers.md
[edition]: ../krishnaswami-7f394f5c.md
[advance]: ../../../../Silmaril/SSA/KrishnaswamiDec16/Thread/PoolAdvanceRun/Thms.lean
[detached]: loop-detached.md
[batch]: loop-multiple-outcomes.md
[direction]: loop-directional.md
[bridge]: ra-open-runs.md
[order]: ../../../../Silmaril/SSA/LoopConversion/Cuts/Defs.lean
[api]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Stopping/Thms.lean
[defs]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Stopping/Defs.lean
[base]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Detached/Defs.lean
[forks]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Stopping/Forks/Thms.lean
[trees]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Stopping/Forks/Defs.lean
[ra]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Stopping/RA/Thms.lean
[schedule]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Detached/Stop.lean
[finish]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Detached/Finish.lean
[lift]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Multiple/Lift.lean
[child]: ../../../../Silmaril/SSA/ThreadLaws/ChildStops/Defs.lean
[client]: ../../../../tests/ssa/loop-conversion/Stopping.lean
[stoptest]: ../../../../tests/ssa/loop-conversion/AttachedStop.lean
[marks]: ../../../../tests/ssa/loop-conversion/StoppingMarks.lean
