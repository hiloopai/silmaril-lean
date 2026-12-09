# Finite reply-dependent Maurer control

A successful reference execution determines a word of action names. At a
fixed machine interface, the least operation table needed by a family of
such executions is exactly the [MaurerWP least table](maurer-wp.md) for
those words. No transition is required merely because it occurs in a
different branch.

## Execution

In [MaurerControl.Defs](../../Silmaril/Semantics/MaurerControl/Defs.lean),
`Tree.done` returns the current state with empty lists. At `Tree.action a next`,
`eval` takes the step, reads the Boolean in the named cell of the **post-state**
and follows `next false` or `next true`. Success returns the chosen word, its
replies and the final state. Any undefined step on that path gives `none`.
`Satisfies H d` requires a successful outcome meeting each request's predicate,
even when the predicate is constantly true.

The [theorem header](../../Silmaril/Semantics/MaurerControl/Thms.lean) gives
the one-step proof rule `eval_action_iff`. By `observations`, running the
recorded word reproduces both observations. `eval_total` gives success on
`MaurerUB.Machine.total T`. For straight-line trees `Tree.ofWord w`,
`eval_ofWord` recovers word execution including UB, and `wp_ofWord` recovers
the existing strict state WP. This theory covers finite trees only.

## Reduction to reference paths

Let `sat : Satisfies H d` for an arbitrary index type. Set
`L := MaurerWP.Partial.leastMachine H (paths H d sat)`. The word requests
retain each start and require definedness alone. `paths_word` identifies the
word from any proof of the corresponding successful evaluation.

* `replay` preserves the whole outcome if the replacement table keeps the
  reference successors at the visited operation/input pairs. Each identical
  successor gives the same reply and hence the same continuation.
* `eval_submodel_iff` and `satisfies_iff_paths` reduce success below the
  reference to strict word execution. A successful submodel also succeeds
  in the reference, so determinism rules out a different successful path.
* `least_defined` identifies the domain of `L` with the union of the
  footprints after mapping names through `H.op`. Aliases share a transition
  even if they read different cells.
* `eval_of_least` preserves every required outcome in any table extending
  `L`. For tables below `H`, `satisfies_iff` makes this lower bound necessary
  as well. `least_sufficient` packages leastness. By `satisfies_mono`, an
  infeasible reference has no sufficient submodel.

The order is `MaurerWP.Submodel`. Only the operation table varies.
The evaluator uses the existing noncomputable readout. Path selection and
restriction for arbitrary families are also noncomputable.

## Example

[Example.conditional](../../Silmaril/Semantics/MaurerControl/Example/Thms.lean)
uses the [two-flag machine](../../Silmaril/Semantics/MaurerUB/Examples/Defs.lean).
From `ok`, `signal` sets `fault` and reads false. The false branch clears
the fault, replies true and restores `ok`. The least model keeps just
`(signal, ok)` and `(clear, fault)`. Signaling again at `fault` is UB.
Changing the first name to `signalAndCheckError` keeps the step but reads
true, selects that omitted transition and makes the whole evaluation undefined.

## Source and checks

Bergstra and Middelburg, [On the Operating Unit Size of Load/Store
Architectures](https://arxiv.org/abs/0711.0838v2), §§2–3, give the background
on Boolean control and total Maurer machines. SHA-256 of the v2 PDF
`1e101c483840c52566054acb49c44b9f97c61f008cd198fe684f669acd4de29b`.
The partial tree semantics and footprint reduction are developed here.

With the repository's pinned toolchain, run

```sh
topic=Silmaril.Semantics.MaurerControl
make check CHECK_TARGETS="+$topic.Thms +$topic.Example.Thms +$topic.Audits"
lake env leanchecker --fresh "$topic.Example.Thms"
```
