# Moving a conversion across a loop with one total round body

**Either round body can supply the total typing.** On the designated
standard SC heap, the two-way round square then lifts to loop equality
for a terminating private conversion with any number of outcomes.
There is no separate condition on workers that survive feedback.
The exit can be partial and the loops can run forever.

[Neel Krishnaswami][notice] proposed [case (c)][original] of *SSA-v2*,
unchanged at [1eabe0e3][later]. He asks for both directions with one
result and the forward direction with any number of results.
He authored the [concurrent model][model], label judgments and
observers for sequencing and iteration. The proof below and its
extension of the backward direction to several outcomes are
independent Silmaril work.

## Which rule applies?

Use [SSA.LoopConversion.TotalRound][api]. Write ≤ for
[Labels.Ordered J][order]. Let t and u be the original and converted
bodies, h the conversion and e the common exit. Substitution runs
the left operand first. Define

- P = `t.ssubst (Labels.edge h)` and Q = `h.ssubst u`.
  The edge preserves exits and converts only feedback.
- X = `.fix e t` and Y = `h.ssubst (.fix e u)`.

Supply partial label typings for e, h and the body without a total
typing. The total typing of the other body implies its partial one.
The judgments test every admitted input, including its tokens and
obligations. Termination excludes base divergence on admitted heaps.

| Round comparison | Totally typed body | Conversion assumptions besides termination | Theorem | Conclusion |
| --- | --- | --- | --- | --- |
| P ≤ Q | u | Local syntax and semantic silence | `backward_of_total_target` | X ≤ Y |
| P ≤ Q and Q ≤ P | t | Local syntax and semantic silence | `backward_of_total_source` | X ≤ Y |
| Two-way square | u | Privacy | `simulation_of_total_target` | X ≃ Y |
| Two-way square | t | Privacy | `simulation_of_total_source` | X ≃ Y |

Semantic silence tests `h ; ⊥ ≤ ⊥` at the final label type.
[Privacy][private] requires local syntax and stable base actions.
It supplies silence with the validity and termination premises.
The equations also use the [previous forward proof][direction].
The five open SC observations are completed pools, reachable observer
states, autonomous divergence after reaching a given observer state,
infinitely many marked moves on one run, and joint deadlock.

For Krishnaswami's [store of a loop parameter][store], use
`Flush.private_flush`, `Flush.total` and `Flush.single` with
[the single-outcome rule][one]. Neither body needs total typing and
the overwritten names need not be retained. Single counts both the
returned value and final heap. For a general semantically silent
conversion, privacy or equivalence to a private representative still
needs justification before using the previous forward proof.
For several private outcomes and two partial bodies the unrestricted
backward implication remains open. See the [worker condition][stop]
and the [ordinal test][rank].

## Why one body suffices

1. Fix an exact finite observer history. Up to permutations fixing the
   letters, a worker has finitely many relevant next steps. For an
   external move the letter fixes the new pool and observer state.
   Only finitely many intersections of the new reservation with the
   names of the remaining letters matter. The observer itself may
   have infinitely many choices.
2. If no reachable target state admits autonomous divergence, there
   is a [greatest actual endpoint][greatest] for the attainable
   ordinal mark tests of each feasible history. Otherwise an optimal
   internal step could defer the next letter indefinitely. At a
   conjunction all tests can now use one endpoint. At a mark extend
   the history and split the matching path at the same prefix.
3. A [certificate for Q][certificate] rules out such divergence.
   If only P has a certificate, use Q ≤ P to transfer a supposed
   divergence to P. The partial conversion postcondition allows an
   existential lockset. [Relaxing the main thread's level checks][levels]
   for the divergence proof preserves each child's original certificate.
   This does not assert total typing of the conversion at the given
   output invariant.
4. The generic `noRankDrop` proves the ordinal inequality on the
   literal rounds. It assumes equivariance, no invention, W1, local
   action, no defined empty base step and finite branching up to
   renaming at the round result. It needs no silence. Use
   [Ranked.backward][rankapi] with silence and finite branching at
   its combined result type to obtain all five tests.

## A worker forks after feedback

The [client][client] chooses between two stores with different tags
and heaps. One branch exits. The other forks an attached worker
and returns its ID. The converted round also writes two and restores
zero. The store restoration law proves the square. The actual loop
trees differ. Both total typings are proved and each is used
separately. The client also derives the [open RA equation][ra]
on current histories with compatible observers and erased resources.

From one fixed admitted start, for **every positive batch length**
the parent can post feedback with a handle and running table entry.
The corresponding worker is poised to fork and can actually spawn
a fresh child in the next step. This refutes `StoppingBatches`,
even though that condition may choose an arbitrarily large length.
The test asserts possible executions and makes no fairness claim.

```sh
m=Silmaril.SSA.LoopConversion.SilentTransfer
api=Silmaril.SSA.LoopConversion.TotalRound.Thms
lake build --wfail "+$api" "+$m.Directional.Thms" "+$m.Single.Thms" \
  "+$m.Stopping.Forks.Thms" "+$m.Stopping.RA.Thms" "+$m.Detached.Immediate.Thms" \
  "+$m.Detached.RA.Thms" "+$m.Multiple.Thms" +Silmaril.SSA.LoopConversion.Alternatives.Thms \
  +Silmaril.SSA.LoopConversion.Reset.Thms +Silmaril.SSA.Refinement.UniformReserve.Fork.Thms \
  +Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruFlip.Thms \
  +Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruLoop.Thms \
  +Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEJA.Thms
t=tests/ssa/loop-conversion
mkdir -p ".lake/build/lib/lean/$t"
for c in SingleOutcome MultipleOutcomes Directional Detached DetachedStop Stopping AttachedStop StoppingMarks TotalRound; do
  lake env lean -DautoImplicit=false -DwarningAsError=true \
    -o ".lake/build/lib/lean/$t/$c.olean" "$t/$c.lean" || exit 1
done
lake env leanchecker --fresh "$api"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[original]: https://github.com/neel-krishnaswami/ssa-v2/blob/40205948d21147ae5b2b42aff969102051e0c930/notes/concurrent/ghost.md#L237-L331
[later]: https://github.com/neel-krishnaswami/ssa-v2/blob/1eabe0e321b0c303a8405ad3c13431e4d40012a0/notes/concurrent/ghost.md#L315-L331
[model]: ../current-model.md
[order]: ../../../../Silmaril/SSA/LoopConversion/Cuts/Defs.lean
[private]: ../../../../Silmaril/SSA/LoopConversion/Labels/Defs.lean
[api]: ../../../../Silmaril/SSA/LoopConversion/TotalRound/Thms.lean
[one]: loop-single-outcome.md
[direction]: loop-directional.md
[store]: loop-flush.md
[stop]: loop-stopping.md
[rank]: loop-ranks.md
[rankapi]: ../../../../Silmaril/SSA/LoopConversion/Ranked/Thms.lean
[greatest]: ../../../../Silmaril/Proofs/SSA/LoopConversion/TotalRound/Greatest.lean
[certificate]: ../../../../Silmaril/Proofs/SSA/LoopConversion/TotalRound/Certificate.lean
[levels]: ../../../../Silmaril/Proofs/SSA/LoopConversion/TotalRound/Levels.lean
[client]: ../../../../tests/ssa/loop-conversion/TotalRound.lean
[ra]: ra-open-runs.md
