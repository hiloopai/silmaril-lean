# One-way refinement of threaded loops

**One round inequality suffices for inclusion of all five open
observations of the original loop in those of the converted loop.**
The conversion must be private, terminating and have a unique result
and final heap per admitted input. The rounds may lose names and
leave children running. The inclusion can be strict.

[Neel Krishnaswami][notice] proposed both simulations in *SSA-v2*,
`notes/concurrent/ghost.md`, lines 237–283 and 315–331 at
`40205948d21147ae5b2b42aff969102051e0c930`, case (c).
The proof here is Silmaril's application of his [one-way iteration
theorem][stage] and [standard SC stages][halves] to the earlier
[recording argument][descent]. His [edition through 7f394f5c][edition]
and [current model at 1eabe0e3][current] have the same Lean tree.
See the [references][papers].

## Which direction do you have?

Import [`Silmaril.SSA.LoopConversion.SilentTransfer.Directional.Thms`][api].
Use the namespace `SSA.LoopConversion.SilentTransfer`. On the designated
standard heap, write `a ≤ b` for [`Labels.Ordered J a b`][ordered].
Read `a.ssubst b` as “run a, then b”. `Labels.edge h` converts a
right return and leaves a left exit alone.

| Available round comparison | Theorem | Loop comparison |
| --- | --- | --- |
| `t.ssubst (Labels.edge h) ≤ h.ssubst u` | `backward_of_single` | `.fix e t ≤ h.ssubst (.fix e u)` |
| `h.ssubst u ≤ t.ssubst (Labels.edge h)` | [`forward`][old] | `h.ssubst (.fix e u) ≤ .fix e t` |
| Two-way square | [`simulation_of_single`][eq] | Equality at the original invariant `J` |

Use the [same four partial threadwise typings][eq] of the common exit
`e`, original round `t`, converted round `u` and conversion `h`.
Only the first row is new. The second permits multiple conversion
outcomes. The first and third require `Labels.Single J h` in addition
to `Labels.Private h` and `Terminates J h`. Privacy requires local
syntax and stable base actions. Neither round has to be local.

At every admitted environment, input and owned part, the order compares
final pools, reachable observer states, subsequent autonomous divergence,
infinitely many marked moves on one run, and joint deadlock. Known names
must cover the input, environment and part. Observer starts must be
named and fitting.

## Why the reverse inequality is unnecessary

The [proof][proof] saves the result of a real conversion and an inverse
that restores what it overwrote. An auxiliary round restores, runs
the original round and saves again at feedback. Uniqueness ensures
that converting a restored input cannot give a different result or
heap. Forgetting the inverse now gives a pure projection satisfying
the single round inequality.

Krishnaswami's forward and [backward stages][back] supply the
infinite-observation hypotheses of `LeRet.unif_runs_of_stage`.
That theorem iterates the inequality for the projection. Undo the
saved conversion and append the common exit to obtain the result.
The proof needs no reverse comparison, rank, retention, bounded
feedback or joined-child hypothesis.

## Apply it to release–acquire memory

`loop_fillings` gives both fillings their run type using the four
typings alone. For `R : RAV.Over (model A).Mt Mem`,
`backward_ra_of_single` gives the [open RA filling order][ra].
Pass it and the two typings to `RAOpenRuns.holed` for a run-typed
program, even with a nonempty stop post.
`backward_ra_closed_of_single` gives [closed contextual inclusion][closed].

The open comparison uses compatible observers and current histories.
The closed test uses a returning main, empty initial tokens and
a view current on owned memory. Both observe erased resources.
A caller converting a cell containing one into a cell containing
zero can use the following example.

```lean
module
import Silmaril.SSA.LoopConversion.SilentTransfer.Directional.Thms
import Silmaril.SSA.LoopConversion.Reset.Thms

namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref LoopConversion LoopConversion.SilentTransfer RunEffects.Judgment
open scoped ProdAlg

example {t u : Label (A := ℕ) (.prod done loc) loc}
    (vt : CValidLab (.prod output (holds 1)) t (holds 1))
    (vu : CValidLab (.prod output (holds 0)) u (holds 0))
    (le : Labels.Ordered (holds 1) (t.ssubst (Labels.edge (put 0))) ((put 0).ssubst u)) :
    RARunContexts.CtxLe (RAV.overT ℕ) (thr ℕ).sem (Label.ty output (holds 1)) ∅
      (Label.fill (.fix .stoup t)) (Label.fill ((put 0).ssubst (.fix .stoup u))) := by
  have exit : CValidLab (ξ := Comp.all9BA []) (output (A := ℕ)) .stoup output :=
    SafeRel.ValidLab.stoup (R := scPart (thr ℕ)) scPart_ret output
  have valid := put_total (A := ℕ) 1 0
  have priv := put_private (A := ℕ) 0
  exact backward_ra_closed_of_single exit vt vu valid.forget priv
    (terminates_of_total priv valid) (put_single 1 0) le (RAV.overT ℕ)

end SSA.Designated.SC.Std.PrivateStore
```

## Why equality would be too strong

The [new test][client] reuses [the earlier client][fixture]. On one
infinite execution of the original loop, every backedge adds a fresh
detached child and the parent forgets the ID on the next conversion.
The workers are ready to stop. The schedule keeps running the parent.
Now let the converted round choose between its previous code and
an immediate exit. The existing round equation and the left choice
give the required inequality. The converted loop can still diverge.

In `returns` a write, the right choice and a return reach a completed
pool. The original loop satisfies an empty return postcondition, so
`noMatch` excludes this pool at every final reservation. The converse
loop and round inequalities fail, as do the two-way square and the
earlier three-way guard. `extraReturnRA` witnesses the same extra
return from the same current initial history, allowing any final
history. `appliedClosed` uses a real label invocation and proves
inclusion. The strict RA separation is for the open order.

The result does not settle arbitrary multiple outcomes with live
children, semantic silence alone, run-only input typings, syntactic
derivability, atomic memory or raw-history equality. There is no
fairness premise. The earlier [ghost-free client][erasure] concerns
the two-way equation with separate closed derivations.

## Run the checks

Save the example as `Example.lean`. Only the test imports the
private fixtures of `SingleOutcome`. Compile that unchanged file
at its full module name first.

```sh
m=Silmaril.SSA.LoopConversion.SilentTransfer.Directional.Thms
lake build --wfail "+$m" +Silmaril.SSA.LoopConversion.SilentTransfer.Multiple.Thms \
  +Silmaril.SSA.LoopConversion.Reset.Thms +Silmaril.SSA.Refinement.UniformReserve.Fork.Thms \
  +Silmaril.SSA.LoopConversion.Alternatives.Thms +Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruFlip.Thms \
  +Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruLoop.Thms
t=tests/ssa/loop-conversion
mkdir -p ".lake/build/lib/lean/$t"
lake env lean -DautoImplicit=false -DwarningAsError=true \
  -o ".lake/build/lib/lean/$t/SingleOutcome.olean" "$t/SingleOutcome.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true "$t/Directional.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true Example.lean
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[papers]: ../papers.md
[edition]: ../krishnaswami-7f394f5c.md
[current]: ../current-model.md
[descent]: loop-loss-descent.md
[eq]: loop-single-outcome.md
[api]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Directional/Thms.lean
[ordered]: ../../../../Silmaril/SSA/LoopConversion/Cuts/Defs.lean
[old]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Directional.lean
[stage]: ../../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolStageUnif/Thms.lean
[halves]: ../../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/UnifHalves/Thms.lean
[back]: ../../../../Silmaril/SSA/Krishnaswami76b54c82/Std/UnifHalves/Thms.lean
[ra]: ra-open-runs.md
[closed]: ../../../../Silmaril/SSA/RARunContexts/Defs.lean
[client]: ../../../../tests/ssa/loop-conversion/Directional.lean
[fixture]: ../../../../tests/ssa/loop-conversion/SingleOutcome.lean
[erasure]: ../../../../tests/ssa/loop-conversion/SingleOutcomeRA.lean
