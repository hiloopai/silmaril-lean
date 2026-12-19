# Moving a private conversion across a threaded loop

**A unique result and final heap suffice for the conversion.** On the
designated standard heap, a terminating private conversion can discard
fresh names on every backedge while detached children stay live. Given
the two-way equation for one round and the four partial typings below,
the two loops agree on all five open SC observations.
For a single round inequality, see [one-way loop refinement](loop-directional.md).

[Neel Krishnaswami][notice] proposed the directional simulations in
*SSA-v2*, `notes/concurrent/ghost.md`, lines 237–283 and 315–331 at
`40205948d21147ae5b2b42aff969102051e0c930`, case (c). He proved
[standard SC uniformity on runs][unif] at `0ac54b9f`.
The [edition][edition] at `7f394f5c8c21de5007736dc2c4e6437b224cf017`
and his [current model][current] at
`1eabe0e321b0c303a8405ad3c13431e4d40012a0` have the same Lean tree.
Silmaril's corollaries apply his result to the earlier independent
[recording and projection argument][descent]. This resolves the
single-outcome question left open there. See the [references][papers].

## From the round to the loop

Import [`Silmaril.SSA.LoopConversion.SilentTransfer.Single.Thms`][api].
Use the namespace `SSA.LoopConversion.SilentTransfer`. Read
`a.ssubst b` as “run a, then b”. A round returns either an exit
argument or a parameter for the next round.

| Input | Required judgment |
| --- | --- |
| Common exit `e` | `CValidLab L e K` |
| Original round `t` | `CValidLab (.prod K J) t J` |
| Converted round `u` | `CValidLab (.prod K J') u J'` |
| Conversion `h` | `CValidLab J' h J`, `Labels.Private h`, `Terminates J h`, `Labels.Single J h` |
| [Square][square] | `UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h` |

The square compares `t.ssubst (Labels.edge h)` with `h.ssubst u`
on the original invariant `J`. The edge leaves a left exit alone and
converts a right return. The loop equation compares `.fix e t` with
`h.ssubst (.fix e u)` on that same invariant.

[Privacy][private] requires local syntax and stable base actions.
Termination excludes divergence on each admitted input heap.
`Single` counts the entire nominal outcome, including the updated
heap. Together these premises yield one returning outcome there.
Use `terminates_of_total` if the private conversion has a total typing.
Neither round needs to be local, terminating or deterministic.

The [reduction][reduction] records how to undo a real conversion,
then uses a pure projection to forget that record. Its last premise is
`(poolEqRuns A).Unif` on arbitrary nominal carriers. Krishnaswami's
`SSA.V7f394f5c.SC.Std.unif_std` discharges it. The extra import is
private to this opt-in header. No rank, support retention, feedback
bound or joined-child hypothesis remains.

## Choose a conclusion

| Theorem | Conclusion |
| --- | --- |
| `simulation_of_single` | Historical standard SC `CEqLab` |
| `simulation_runs_of_single` | `CEqLabRuns (poolEqRuns A)` |
| `simulation_contract_of_single` | [Native label contract][institution] at every environment and incoming value |
| `simulation_ra_of_single` | [Open RA equation][ra] for the two label fillings |
| `simulation_ra_closed_of_single` | [Closed RA contextual equality][closed] for the same fillings |

Open observations track final pools and observer states, reachable
observer states, subsequent autonomous divergence, infinitely many
marked moves in one run, and joint deadlock. The RA theorems take
`R : RAV.Over (model A).Mt Mem`. Use `RAOpenRuns.Equation.holed`
with a run-typed program. Open comparisons use compatible observers
and current histories. The closed test uses a returning main with
empty initial tokens and a view current on its owned memory. It
compares outcomes after erasing histories. The standard machine
supplies the condition excluding defined empty base actions.

The separate [erasure client][erasure] applies the closed equation
to a returning run-typed context. If both fillings denote closed
regions with their own partial derivations and the start satisfies
the common entry condition, [ghost erasure][ghost] excludes faults
and preserves each program's ordinary outcomes on the base machine.
The entry condition includes the full obligation at infinity.
The client drops the extra deadlock tag and compares divergence and
nominal returns after erasing histories. This comparison requires
both derivations and says nothing about deadlock on the base machine.

The rule uses semantic, partial threadwise premises. Syntactic
derivability, arbitrary run-only input typings, multi-outcome
conversions with unrestricted live peers, atomic memory and equality
of raw histories remain outside its scope.
See the [drained-batch result][multiple] for multiple outcomes.

## Apply the rule to a store

Suppose the old round expects a cell holding one and the new round
expects zero. Use `put 0` to change the representation. This gives
the privacy, termination and uniqueness proofs. Supply the two
round typings and prove the square for your programs. The exit
below just returns its argument. Save the example as `Example.lean`.

```lean
module
import Silmaril.SSA.LoopConversion.Reset.Thms
import Silmaril.SSA.LoopConversion.SilentTransfer.Single.Thms

namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref LoopConversion.SilentTransfer
open scoped ProdAlg

example {t u : Label (A := ℕ) (.prod done loc) loc}
    (vt : CValidLab (.prod output (holds 1)) t (holds 1))
    (vu : CValidLab (.prod output (holds 0)) u (holds 0))
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq ℕ) output (holds 1) (holds 0) t u (put 0)) :
    CEqLab (PoolOrders.SC.Std.poolEq ℕ) output (.fix .stoup t) ((put 0).ssubst (.fix .stoup u)) (holds 1) := by
  have exit : CValidLab (ξ := Comp.all9BA []) (output (A := ℕ)) .stoup output :=
    SafeRel.ValidLab.stoup (R := scPart (thr ℕ)) scPart_ret output
  have valid := put_total (A := ℕ) 1 0
  have priv := put_private (A := ℕ) 0
  exact simulation_of_single exit vt vu valid.forget priv (terminates_of_total priv valid) (put_single 1 0) sq

end SSA.Designated.SC.Std.PrivateStore
```

## A fresh child at every backedge

Silmaril's [client][client] starts with cell 0 holding zero, root 3
and a remembered ID. Conversion stores zero and forgets the ID. The original
round converts, forks, detaches and remembers the new ID. The other
round first writes one and restores zero, then forks, detaches and
converts. The [store restoration law][reset] proves the semantic
square. The actual loops have different second instructions.

From one fixed admitted start, every positive length has a finite
execution posting the original batch's right return with exactly that
many workers still in the pool. Each child is ready to stop, but the
schedule runs only the parent. The last child ID is detached, fresh
relative to the start, and erased by the conversion. Hence `DrainedBatches` fails.
One-round returns from every remembered ID also refute well-founded
`NewLoss`, which rules out a well-founded loss rank. Individual
feedback witnesses in this relation can use different runs.

Separately, `repeatedLoss` connects infinitely many heads of the
actual original loop by internal steps. Each link adds a fresh live
worker to the pool. Its ID is absent from the previous entry and
the next conversion erases it from the parent's parameter and owned
part. The child keeps its ID in the pool. Strict growth ensures each link
takes at least one step. The client proves possible divergence of
both loops beside a still observer and realizes it from a current
history in the timestamped RA model. This makes no assertion of
fairness or of divergence on every schedule.

```sh
m=Silmaril.SSA.LoopConversion.SilentTransfer.Single.Thms
lake build --wfail "+$m" +Silmaril.SSA.LoopConversion.SilentTransfer.Multiple.Thms \
  +Silmaril.SSA.LoopConversion.Reset.Thms +Silmaril.SSA.Refinement.UniformReserve.Fork.Thms \
  +Silmaril.SSA.RAGhostFree.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Example.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/loop-conversion/SingleOutcome.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/loop-conversion/SingleOutcomeRA.lean
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[papers]: ../papers.md
[edition]: ../krishnaswami-7f394f5c.md
[current]: ../current-model.md
[unif]: ../../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/UnifStd/Thms.lean
[descent]: loop-loss-descent.md
[reduction]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Descent/Thms.lean
[api]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Single/Thms.lean
[private]: ../../../../Silmaril/SSA/LoopConversion/Labels/Defs.lean
[square]: ../../../../Silmaril/SSA/Refinement/UniformDer/Local/Defs.lean
[institution]: ../../../../Silmaril/SSA/StandardClosedRuns/Institution/Thms.lean
[ra]: ra-open-runs.md
[closed]: ../../../../Silmaril/SSA/RARunContexts/Defs.lean
[multiple]: loop-multiple-outcomes.md
[client]: ../../../../tests/ssa/loop-conversion/SingleOutcome.lean
[reset]: ../../../../Silmaril/SSA/LoopConversion/Reset/Thms.lean
[erasure]: ../../../../tests/ssa/loop-conversion/SingleOutcomeRA.lean
[ghost]: ra-ghost-free.md
