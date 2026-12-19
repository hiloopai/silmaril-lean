# Loop conversion with live detached workers

**A choice of private conversions can move across a threaded loop even
when the original pool still has live workers at feedback.** One
sufficient condition is that each surviving worker is detached and
has only a well-founded tree of base actions leading to stop. The
conversion can erase fresh names and change the owned heap.

[Neel Krishnaswami][notice] proposed case (c) in *ssa-v2*,
`notes/concurrent/ghost.md`, lines 237–283 and 315–331 at
`40205948d21147ae5b2b42aff969102051e0c930`. He authored the
standard pool, the label judgments and the [local scheduling theorem][local].
The detached-worker criteria, stop proof, loop comparison and examples
here are independent Silmaril work building on the [batch proof][batch].
See the [source references][refs].

## Relation to the standard rules

The [public notice][notice] dates Krishnaswami’s [current model][model]
to `1eabe0e321b0c303a8405ad3c13431e4d40012a0`. The Lean tree is the
same as in [his pinned edition][edition] at
`7f394f5c8c21de5007736dc2c4e6437b224cf017`.
The model guide’s first table starts from derivations and states their
soundness guarantees. Here the hypotheses are already semantic. No
equation table, flag or derivation is an input or a conclusion.

In the [loop comparison table][table], the direction called
`forward` already allows many outcomes. For `backward` and
`simulation`, the later [single-outcome rule][one] allows arbitrary
workers. The [multi-outcome rule][batch] checks drain. Here we
weaken drain and transfer infinitely many marks from the original
loop in [case (c)][coverage]. We check absence from the thread
table only at live worker IDs. Other thread and lock entries
may remain present.

The [stopping-worker rule](loop-stopping.md) also admits attached workers
with the same well-founded base code. It includes a marked feedback
example where an enabled worker can never finish.

## Choose the premise

Work in `SSA.LoopConversion.SilentTransfer` on the designated
standard SC heap. Use the same four partial threadwise `CValidLab`
judgments as in the [one-way rule][one] for the exit `e`, original
round `t`, converted round `u` and conversion `h`. The original
and converted invariants are `J` and `J'`. Require `Labels.Private h`
(local syntax and stable actions) and `Terminates J h` (no autonomous
divergence of the base computation on admitted heaps). Total validity
of the private conversion suffices for termination.

Write `a ≤ b` for [`Labels.Ordered J a b`][order]. Stoup substitution
`a.ssubst b` runs `a` before `b`. The label `Labels.edge h` converts
right returns and leaves left exits alone.

| Round premise | [SC theorem][api] | Conclusion |
| --- | --- | --- |
| `t.ssubst (Labels.edge h) ≤ h.ssubst u` | `backward_of_detached` | `.fix e t ≤ h.ssubst (.fix e u)` |
| Two-way `UniformDer.Square` | `simulation_of_detached` | `CEqLab` between the same loops |

Both rows require [`DetachedBatches`][defs] on the **original**
body at every environment and obligation. Fix an admitted entry
and a named, fitting singleton start beside an observer. For every
lower bound choose a batch length at least that large. At **every**
reachable state of that batch with a right return in the root's
outbox, each live pool worker must have no thread-table entry and
satisfy `BaseToStop`. The chosen length may depend on the start.
This leaves left exits, the observer's threads, the converted body
and the common exit unrestricted by the worker test.

Two ways to discharge it are available.

- `DrainedBatches.detached` covers batches with no live worker.
- [`DetachedBatches.of_immediate`][immediate] checks each original
  round tree. The parent may return, take base actions or fork a
  worker, then detach that child as its very next instruction.
  `Immediate.bind` composes these checks. Other threads may run
  between the fork and the detach. The proof covers those
  interleavings and a child that stops before the detach.

The comparison includes final pools, reachable observer states,
subsequent autonomous divergence, infinitely many marks on one
execution, and joint deadlock. The existing reverse [order][one]
needs no worker test. Neither direction asks for a separate
inequality for each outcome.

## Why the remaining workers can finish

1. [`stopRest_marks`][stop] takes an actual detached stop. The
   running ID and the names in the total heap must be known. The
   run token, its postcondition, absent table entry and a join with
   the rest justify the step. The worker's part goes to rest. A
   simulation runs this stop early and skips the delayed stop at
   most once. From then on the configurations agree and the
   simulation allows a larger reservation on the delayed side.
   It does not keep deleting the ID if the key is reused.
2. [`finish_detached`][finish] starts with a known, good pool and
   an infinitely marked run. Schedule each base action by
   Krishnaswami's `advance_inf`, choosing a successor that retains
   infinitely many marks. Induct on the worker tree to reach stop,
   then on the number of workers. There is a finite internal path
   to an empty live pool with the **same entire outbox and observer
   state** and an infinitely marked suffix. Ownership and the
   reservation may change. No scheduler fairness is assumed.
3. [Extend the marked batch][lift] before matching its endpoint.
   The observer still records the mark and the outbox keeps the return.
   Recompute the known names and split at this later endpoint. The
   [batch argument][batch] can now select a concrete conversion
   outcome for the remaining well-founded test and match the full
   endpoint. The outcome can depend on the test.

## Release–acquire consequences

The optional [RA header][ra] uses the [non-atomic bridge][bridge].
`backward_ra_of_detached` gives `RAOpenRuns.FillLe` for any
`RAV.Over` the standard SC machine. Use `loop_fillings` for the
run typings. `simulation_ra_of_detached` gives an open equation.
Apply `RAOpenRuns.Equation.holed` at a run-typed test or
`RAOpenRuns.Equation.closed` with equivariance and standard
nonblocking to compare closing outcomes. The observer sees erased
resources.

In a [closing test][closing], Krishnaswami’s [`R.CurAt V w m`][current]
requires a part of the initial history `m` that erases to the owned
heap `w` and is current at view `V`. The passive frame can be stale.

For example, call either loop in the [client][client] with its cell
at address 0. Use its canonical history and view. Add the passive cell
at address 9 with timestamp 5 from the [Sail worker test][sail].
The lifted view has timestamp 0 at address 9. It is stale on the
whole history, yet the part at address 0 witnesses `CurAt`. The
client’s `ra.test` gives equal erased outcomes. The Sail test extends
Krishnaswami’s fork/join example. Its `actual_runs` exhibits a
run on a fixed list of binder sets with the initial history at
exit. The loop equation specifies neither the binder list nor
the raw history at exit.

These are semantic results. They do not assert atomic refinement,
equality of raw histories or a syntactic derivation. The general
multi-outcome case with arbitrary surviving workers, or with only
semantic silence of the conversion, remains outside this proof.

## Reproduce the examples

In the [loop client][client], a choice writes 0 or 1 to an owned
cell, returning its address with the corresponding tag. One tag
leads to a fork and detach, the other to exit. The converted body
also writes 2 and restores 0 before the fork. `treesDiffer`
distinguishes the raw loop trees. `alternatives` witnesses both
exits from the same heap. `noBranch` refutes the one-way square
for **each** fixed conversion by producing a return forbidden by
the other side's postcondition.

For either original input tag, `withPeers` posts feedback with
exactly as many live workers as rounds at every positive length.
`failsDrain` excludes the previous batch condition. `repeated`
links consecutive heads of one original loop path, each with a
fresh detached ID. A real conversion exit loses that ID.
`comparison` and `ra` apply the full square in SC and closed RA.

In the [scheduling client][stops], a named observer increments a
counter on every mark while a live worker can flip and stop. A
separate, **unnamed** observer exercises the generic stop lemma
with a nonempty deposited heap and reuse of the key in the thread
table. This second observer is outside the named loop comparison.

From the project root, build the headers and compile the three
unchanged test fixtures before the clients. Of the two new clients,
only the loop test imports these fixtures with `import all`.

```sh
m=Silmaril.SSA.LoopConversion.SilentTransfer.Detached
lake build --wfail "+$m.Immediate.Thms" "+$m.RA.Thms" \
  +Silmaril.SSA.LoopConversion.SilentTransfer.Multiple.Thms \
  +Silmaril.SSA.LoopConversion.Alternatives.Thms +Silmaril.SSA.LoopConversion.Reset.Thms \
  +Silmaril.SSA.Refinement.UniformReserve.Fork.Thms \
  +Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruFlip.Thms \
  +Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruLoop.Thms \
  +Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEJA.Thms
t=tests/ssa/loop-conversion
mkdir -p ".lake/build/lib/lean/$t"
for c in SingleOutcome MultipleOutcomes Directional Detached DetachedStop; do
  lake env lean -DautoImplicit=false -DwarningAsError=true \
    -o ".lake/build/lib/lean/$t/$c.olean" "$t/$c.lean" || exit 1
done
lake env leanchecker --fresh "$m.Immediate.Thms"
lake env leanchecker --fresh "$m.RA.Thms"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[refs]: ../papers.md
[model]: ../current-model.md
[edition]: ../krishnaswami-7f394f5c.md
[table]: loop-silent-transfer.md#which-direction-do-i-need
[coverage]: ../current.md#uniformity-and-loop-simulation
[batch]: loop-multiple-outcomes.md
[one]: loop-directional.md
[bridge]: ra-open-runs.md
[closing]: ../../../../Silmaril/SSA/RARunContexts/Defs.lean
[current]: ../../../../Silmaril/SSA/KrishnaswamiDec16/RA/Inv/Defs.lean
[sail]: https://github.com/hiloopai/silmaril-lean/blob/274e0e677e5c9b7ae014b2dd5f1b445959f193dc/Silmaril/Proofs/Machine/MemInterface/V2/Sail/RAVLifetime/Regression.lean
[order]: ../../../../Silmaril/SSA/LoopConversion/Cuts/Defs.lean
[api]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Detached/Thms.lean
[defs]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Detached/Defs.lean
[immediate]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Detached/Immediate/Thms.lean
[ra]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Detached/RA/Thms.lean
[local]: ../../../../Silmaril/SSA/KrishnaswamiDec16/Thread/PoolAdvanceRun/Thms.lean
[stop]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Detached/Stop.lean
[finish]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Detached/Finish.lean
[lift]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Multiple/Lift.lean
[client]: ../../../../tests/ssa/loop-conversion/Detached.lean
[stops]: ../../../../tests/ssa/loop-conversion/DetachedStop.lean
