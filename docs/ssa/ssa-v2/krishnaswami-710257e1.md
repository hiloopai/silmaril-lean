# Which infinite runs survive the backward simulation?

[Neel Krishnaswami][notice] proves a new simulation for **pool steps
and marked observer moves counted together** in *ssa-v2* at
`710257e12e8dac0ef061768bb347ce4983dafd56`.
Silmaril’s [example][example] treats a source that can run on pool
steps alone. Under the conditions below, the target then has
**infinitely many actual marked observer moves**.

Use [`Silmaril.SSA.Krishnaswami710257e1.Thms`][root] for this
edition. It includes the [two earlier invariants](krishnaswami-6807f849.md)
and the [113-rule soundness results](krishnaswami-4648594c.md#two-routes-from-an-equation-to-both-schedulers).
The [current import][current] also exposes all three.

## Mixed runs

A run of `Sys.live S` can count each pool step towards progress.
It may have no marked move of `S`. Krishnaswami’s
[`back_live`](krishnaswami-unif-counting.md#choose-the-run-theorem)
takes such a run beside a lazy observer. It assumes the model laws
`BackHyp`, initial knowledge and the initial invariant with empty ghost.
On **every reachable source state** it requires

- the marking `F` to hold at the enclosed base state,
- an empty source outbox and safe actions,
- agreement of the displayed and stored tokens (`ShownAt`).

One list of bindings then works for every related target. Each target
admits a live run beside the liberal observer. `back_live_start`
constructs one such target from `BackStart` if permutations fixing
the permanent names preserve `F`. The [standard heap examples](krishnaswami-unif-counting.md#what-the-hypotheses-exclude)
show that an empty outbox at entry can become nonempty at the next
return. They also exhibit a token mismatch at a constructed middle
state of a binding.

The earlier theorem `back_inf` uses the constant false marking and
arbitrarily late inherited marked moves. It obtains token agreement
along the chosen run. The new theorem’s marking hypothesis would
fail at the first state with that choice of `F`.

### Does the halt marking respect renaming?

Krishnaswami flags the permutation premise `hFeq` for the proposed
halt marking as unchecked. His [earlier loop proof][loop] already
uses the corresponding orbit argument. The [first example][example]
checks it for any set `G` of permanent names containing the orbit’s
fixed set `D`. At `E.halt Hh`, the marking requires the halt bit
and membership of the base state in the orbit `Hh` of a chosen state
under permutations fixing `D`. A permutation fixing `G` preserves the
bit. Composing it with the orbit witness gives another witness fixing
`D`. This discharges `hFeq` under `D ⊆ G`. Whether the stage reaches
and remains in marked states is a separate question.

## Pool steps alone

The [Silmaril client][example] starts at `BackStart`, with
`BackHyp`, the permutation law for `F`, and a marked base state.
It assumes source divergence (`Div`). On every state reachable
**by pool steps alone**, actions must be safe, the outbox empty,
and no thread at bottom. For **each** admissible list, the example
constructs a known, related target with `Inf` in the ordinary
system beside the liberal observer. The empty list is admissible
at every such entry.

Why does the target get infinitely many marks?

1. A `Div` witness either reaches bottom or keeps taking steps.
   Excluding bottom guarantees another step in the witness set.
2. Pool steps leave the lazy observer at the entry state, outside
   the middle of a binding. The initial marking, token agreement
   and admissibility of the chosen list hold throughout.
3. Krishnaswami’s `backInvOk` maintains the source invariant.
   `backStepOk` permits a marked target move for the step because
   `LzBackT.env_eq` identifies the two base states.
4. The successor is again related to a source in the witness set.
   These target states witness ordinary `Inf`.

The conclusion is about the **liberal observer**. The
[earlier divergence example](krishnaswami-6807f849.md#why-the-divergence-proof-avoids-the-failed-move)
needs pool steps or bottom on its input. It cannot consume this
conclusion about observer moves. Neither example establishes
autonomous divergence for the recipient loop.

## What remains for standard uniformity

In refinement §4.15 Krishnaswami proposes the following steps.
The [notes and Lean tree record][pins] includes the preceding
notes-only revision `3fc5e819`. At `710257e1` the new run theorem
leaves these obligations open.

1. **Repair the merge (S5).** The unrestricted `LibJoinOk`
   [fails even with the two extra clauses of `LibJoinX`](liberal-join-counterexample.md).
   Krishnaswami proposes separating the two pools’ run-token IDs and
   restricting the formulas of public run tokens without table entries.
   Exclude private keys and unused stand-ins from the support of
   those formulas. `TokNamed` then rules out a payload containing
   a private token. Prove preservation and transfer for observer
   moves, then connect the result to resumption.
2. **Justify the entry for each round.** Preserve `PreStart`
   along the prefix and separate running source IDs from old results.
   Prove that the stage provides the reachable-state conditions above
   and uses compatible sets of fixed names for the halt marking.
   Silmaril [already supplies the standard heap laws](standard-lazy-back.md)
   for a named observer and an equivariant result map.
3. **Construct the source run (S3–S4).** Prove partial equivariance
   and the simulations for tightened name announcements. Satisfy
   [both lazy guards](krishnaswami-2e3b0cdc.md#where-the-guards-matter)
   and place divergence outside the middle of a binding.
4. **Assemble successive rounds.** Relate finite prefixes
   (`back_reach` in the proposal), handle bottom, and recover
   `divAt` and the marked infinite clause for the original loops.

The unrestricted standard `Unif` remains open at this pin.
The [false-flag soundness theorem](krishnaswami-4648594c.md#two-routes-from-an-equation-to-both-schedulers)
and the [original finite derivability questions](current.md#remaining-proof-questions)
are separate.

## Verify this edition

The [file and name comparison](krishnaswami-unif-counting.md#reproduce-the-comparison)
covers 27 changed SC thread modules. Five public names with source
locations are new and 101 earlier declarations change directly.
The two entry structures gain a marking parameter. The 47-field
`BackInv` and `BackHyp` retain their earlier owners.

The [cumulative check][audit] covers 21,146 distinct public names
with source locations in 960 source modules, including 3,319 definition
values. It also checks 228 rule declarations and 415 recursive
dependencies. A [negative control][control] selects the preceding
`backStepOk`. Its binders fail the comparison. The import makes
3,324 theorem headers from 117 families public. The axiom audit
and fresh kernel replay check proofs separately from the
[comparison of translated expressions][limits].

```bash
m=Silmaril.SSA.Krishnaswami710257e1.Thms
lake build --wfail "+$m" +Silmaril.SSA.KrishnaswamiCurrent.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/cumulative/MarkedSteps.lean
lake env lean --run tests/ssa/cumulative/Closure.lean joint-710257e1
lake env leanchecker --fresh "$m"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[root]: ../../../Silmaril/SSA/Krishnaswami710257e1/Thms.lean
[current]: ../../../Silmaril/SSA/KrishnaswamiCurrent/Thms.lean
[example]: ../../../tests/ssa/cumulative/MarkedSteps.lean
[pins]: ../../../tests/ssa/cumulative/counting-pins.tsv
[audit]: ../../../tests/ssa/cumulative/README.md
[control]: ../../../tests/ssa/cumulative/README.md#what-if-the-step-theorem-omits-the-marking
[limits]: ../../../tests/ssa/cumulative/README.md#limits
[loop]: ../../../Silmaril/Proofs/SSA/KrishnaswamiLoopRuns/Thread/PoolLoopCong6.lean
