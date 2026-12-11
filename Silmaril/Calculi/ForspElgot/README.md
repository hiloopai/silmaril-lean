# Forsp in complete Elgot monads

A balanced Forsp program denotes a Kleisli arrow. Its primitives can be
left open as interaction-tree events or interpreted in a chosen effect
monad. For list-backed stores, interpreting the events gives exactly the
same arrow as interpreting the program directly.

## Commands and expressions

An [`Interpretation A m`](Defs.lean) pairs the rules with a handler
`A.P → A.Store → m A.Reply` for the shared [Forsp carrier bundle](../Forsp/Defs.lean).
A reply can continue, force a value, enter code or fault. The computation
carrier of `m` may live in a larger universe than its values.

| Entry point | Result |
| --- | --- |
| `denoteConfig rules h cfg` | From arbitrary control and frames, an effectful success or fault with the complete store |
| `I.command b` | `Computation A m Unit`, retaining every stack effect |
| `I.expression b` | `Computation A m A.Value`, popping one value on success |

Here `Computation A m` is `ExceptT (Fault A.S) (StateT A.Store m)`. Applying
`.run.run st` exposes the result and final environment, stack and world.
Expression evaluation leaves the remaining stack intact. An empty final
stack gives `underflow`. A machine fault bypasses the pop and retains
the store at the fault. The direct loop uses [`stepM`](../Forsp/Machine.lean)
and [`iter`](../../Semantics/Elgot/Defs.lean), with recursive calls only
for live configurations. It has no fuel parameter.

## Composition

The [sequencing laws](Thms.lean) require a lawful monad and the four
complete Elgot laws. `denoteConfig_save` restores the saved environment
on success and skips the continuation on failure. `denoteConfig_force`
separates an application from its suffix even if a primitive repeatedly
forces another value or enters dynamically constructed code.

`denote_append` and `denoteValue_append` require only the prefix to end
at an instruction boundary. A dangling `quote` would consume the first
object of the suffix. Commands compose by bind. In a composed expression
only the suffix extracts a value. The
[control transfer proof](../../Proofs/Calculi/ForspElgot/Iteration.lean)
uses pure uniformity, naturality and codiagonal to isolate a subcomputation.
It does not need uniqueness of solutions of recursive equations.

[`Interpretation.semantics`](Kleisli/Defs.lean) maps the
[Forsp program category](../ForspCategory/Category/Defs.lean) to
`KleisliCat m`. Its object includes successful and exceptional stores.
Arrows act as the identity on an incoming fault. The
[functor equations](Kleisli/Thms.lean) describe three useful interpretations.

- `map_semantics` changes handlers by a monad morphism preserving iteration.
  This is postcomposition with the induced Kleisli functor.
- `fold_semantics` factors a list-backed interpretation through the open tree
  functor and the canonical event fold.
- `relational_arrow` identifies powerset membership with the existing
  finite-outcome relational functor, including exceptional inputs.

## Operational scope

The [tree bridge](ITree/Thms.lean) uses the independent
[`ForspITree.denote`](../ForspITree/README.md) and the library's
[Elgot fold](../../Semantics/ITreeInterpret/Thms.lean). `fold_denote`
holds for every lawful complete Elgot target. `tree_append` and
`tree_save` prove equality of the weak trees before choosing a handler.
Finite silent delays are unobservable.

The [powerset model](Relational/Thms.lean) accepts any primitive relation
on list stores. `mem_denoteConfig` equates membership with existence of
a finite terminal [`Runs`](../Forsp/Spec.lean) derivation. `mem_code`
recovers the [least solution of the call equations](../ForspTyped/Partial/Thms.lean).
`typed_code` identifies the unique outcome of related, erased simply typed
code under the reference handler.

An infinite path and a blocked primitive each contribute no finite outcome.
Other paths may still return. Only for a total deterministic handler does
`empty_iff_diverges` characterize divergence by emptiness. For another
monad, `observed_denoteConfig` requires a morphism into the powerset model
preserving iteration and agreeing with the primitive relation. The Elgot
equations alone do not specify least execution.

## Build and examples

From the repository root, with the pinned Lake dependencies, run

```sh
lake build --wfail +Silmaril.Calculi.ForspElgot.Kleisli.Thms +Silmaril.Calculi.ForspElgot.Examples.Thms
lake env leanchecker --fresh Silmaril.Calculi.ForspElgot.Kleisli.Thms
lake env leanchecker --fresh Silmaril.Calculi.ForspElgot.Examples.Thms
```

The [examples](Examples/Thms.lean) prove the exact results of `ask quote 42`
on any initial stack. A successful reply returns 42 in world 1. Refusal
preserves the fault in world 2, and disabling the primitive removes both
results. Other examples cover extraction from an empty stack, the reference
factorial printing 120, and divergent self-application.
