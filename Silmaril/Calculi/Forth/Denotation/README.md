# Unbounded Forth semantics

[Project](../../../../docs/projects/forth/README.md) ·
[Machine and operational rules](../Effects/README.md) ·
[Typed Forth](../Typed/README.md) ·
[Forsp Elgot semantics](../../ForspElgot/README.md)

The dictionary and flag test are fixed. A primitive receives the data stack
and world and may replace both, even on failure. It cannot inspect the
return frames. This boundary lets us interpret a recursive call in isolation
and resume its caller on success.

## Choosing an interpretation

| Entry point | Inputs and meaning |
| --- | --- |
| [`instruction`, `block`](Instructions/Defs.lean) | Supply meanings for primitives and names in an ordinary monad. Code is a structural fold. |
| [`denote`, `code`, `calls`](Defs.lean) | Supply the dictionary and a primitive handler. Iterate the shared `Effects.stepM` from any configuration, a fresh block, or a named call. |
| [`tree`, `request`](Tree/Thms.lean) | Leave primitive requests open. The weak interaction tree erases finite silent delays and retains silent divergence. |
| [`relational`](Relational/Thms.lean) | Interpret each primitive by a set of allowed replies. The resulting set contains all finite terminal replies. |

`code rules h words` has type `Store A W → m (Reply A W)`. Values and
machine states live in `Type`. Computations may live in `Type v`, including
the weak trees in `Type 1`. For executable folds with supplied call meanings,
import `Instructions.Defs` alone. Unbounded interpretations are mathematical
models with no fuel parameter.

## Composition and change of handler

[`block_append`](Instructions/Thms.lean) needs only the monad laws.
[`code_block` and `code_append`](Composition/Thms.lean) hold for arbitrary
mutually recursive dictionaries in any [lawful complete Elgot
monad](../../../Semantics/Elgot/Defs.lean). In particular,

```lean
code rules h (xs ++ ys) st = code rules h xs st >>= after (code rules h ys)
```

`after` passes a successful store to the suffix and propagates a fault with
its store unchanged. `denote_save` proves the law at an arbitrary outer
return frame by [transferring control between iterations](../../../Semantics/Elgot/Transfer/Thms.lean).
`runM_denote` resumes the result of any bounded prefix. `tree_append`
gives equality of open trees before any choice of replies.

Each event has the same small reply type. This gives the smallness instance
needed by the [generic tree fold](../../../Semantics/ITreeInterpret/Thms.lean).
`fold_tree` identifies this independent fold with direct iteration in the
target. [`map_fold`, `map_denote`, `map_code`](Fusion/Thms.lean) allow a
change of model by the existing [`IterHom`](../../ForspElgot/Defs.lean),
which preserves pure values, bind and the chosen iteration.

## What the operational correspondence observes

[`Paths.Thms`](Paths/Thms.lean) compares independent paths in the open tree
with the [inductive machine transitions](../Effects/Spec.lean). A primitive
relation may be partial, nondeterministic or infinitely branching.

| Tree observation | Machine observation |
| --- | --- |
| `reaches_iff` | A finite run leaves this residual tree. |
| `returns_iff` | A finite run returns this success or fault and its full store. |
| `mayBlock_iff` | A finite run reaches a request with no allowed reply. |
| `mayDiverge_iff` | There is a single infinite execution. It may make infinitely many requests or eventually continue silently. |
| `bottom_iff` | There is an infinite execution even when no replies are allowed. |

In the proof, a defined tree root yields a finite silent prefix through
partial iteration. The infinite-path proof uses choice to assemble successive
steps. It requires neither a uniform fuel bound nor a fairness assumption.

[`mem_denote`](Relational/Thms.lean) proves exact finite adequacy for
powerset iteration. `eval_iff_mem` recovers the original machine after
discarding the world and the faulting stack. For other models,
[`observed_denote`](Thms.lean) requires an iteration-preserving observation
into the powerset monad that agrees on primitive replies. The complete Elgot
laws alone do not require a least solution.

## Examples and checks

In the [recursive poll](Examples/Thms.lean), one reply finishes and runs a
marker in the caller. Another faults with a changed stack and world. A retry
can disconnect the channel or continue forever. All four behaviors are
possible from the same initial configuration. At a disconnected request the
finite outcome set is empty and there is no infinite path. Purely silent
recursion has an empty finite outcome set too, and folds to the target's
chosen bottom.

Run from the repository root with the pinned Lean toolchain.

```sh
make check CHECK_TARGETS="+Silmaril.Calculi.Forth.Denotation.Thms +Silmaril.Calculi.Forth.Denotation.Examples.Thms"
lake env leanchecker --fresh Silmaril.Calculi.Forth.Denotation.Examples.Thms
```
