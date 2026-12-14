# Denotational agreement of λSSA and compiled Forth

The [forward compiler](../README.md) implements positional λSSA with
Forth words, local frames and a recursive dictionary. With the
[`minimal` handler](Defs.lean), the compiled computation equals the
[Isotope interpretation](../../../../SSA/Isotope/LambdaSSA/Semantics/Erasure/Defs.lean)
with its result encoded on the Forth stack. The equality includes the
target's chosen iteration and all effects of source invocations.

[Public theorems](Thms.lean) · [Forth semantics](../../Denotation/README.md) ·
[Independent operational comparison](../Thms.lean) ·
[Forth project](../../../../../docs/projects/forth/README.md)

## Models and assumptions

| Theorem | Assumptions and observation |
| --- | --- |
| [`compile_eq`](Agreement/Thms.lean) | Any lawful complete Elgot monad `m : Type → Type v`. Source instructions run in `StateT W m`. The input tag is a valid `Fin n`. The result carries the outward label, payload, original stack suffix and final world. |
| [`compile_tree`](Tree/Thms.lean) | Fold the open Forth tree, interpreting structural operations locally and forwarding invokes to `Interaction.request`. This equals the actual λSSA weak tree with its returns encoded. Every reply continuation is retained. The world is inert. |
| [`fold_compile`](Tree/Thms.lean) | Replace `Interaction.request` by any λSSA tree primitive, still with an inert world. For world-changing primitives use `compile_eq` with a tree as the base monad. |
| [`minimal_exact`, `minimal_least`](Handler/Thms.lean) | In the powerset model, for any source instruction relation, the handler supplies the least set of replies satisfying `Control.Exact`. |
| [`Control.compile_iff`](../Thms.lean) | The existing independent operational comparison allows any relation satisfying `Exact`. It observes finite successes. |

In `compile_eq`, a tagged input selects one source region and binds
its argument in slot zero. The right side is

```lean
(Erasure.region bad bad instr (extend input x) (bs i)).run w >>= pure ∘ tagged xs
```

The stack suffix `xs` and the environment `input` are arbitrary.
There is no typing, termination or outgoing-label bound. `term_eq`,
`region_eq` and `entry_eq` cover other calling conventions.
`term_framed`, `region_framed` and `route_eq` retain the local frame
for composition. These statements live in `Forth.Control.Denotation`.

## Which failures are observed?

The handler performs structural operations purely. It delegates an
invocation on a value to the source instruction, preserving any changes
to the world. Abort or an operand of the wrong shape uses the chosen
silent loop. `bad_eq_bottom` identifies this fallback with the bottom
of the state transformer. An effect that precedes the fallback is still
sequenced before it.

The [executable handler](../Defs.lean) can return a fault such as
`.invalidOperand`. `Exact` constrains only successful replies, so it
cannot ensure equality of whole computations. In the powerset model
`mem_minimal` characterizes the replies retained by the new handler.
Leastness here concerns **primitive reply sets**. The general compiler
theorem makes no least-fixed-point assumption. Raw Forth requests
include stack operations, so tree equality is stated **after** the fold.
It does not equate raw step counts or reflect executable faults.

## Why the result covers infinite loops

[`code_loop`](Loop/Thms.lean) takes a denotational equation for each
valid router input. It implements the existing λSSA dispatcher, including
subtraction of the table arity on exit. Region induction proves the router
hypothesis for the compiler's own blocks.

The proof marks the current loop's re-entry separately from nested
calls. Erasing the marks commutes with one Forth step.
[Partitioning iteration](../../../../Semantics/Elgot/Partition/Thms.lean)
groups a router traversal into one round, even when that traversal
itself diverges. [Uniformity and transfer](../../../../Semantics/Elgot/Transfer/Thms.lean)
remove the growing stack of empty return frames and identify the rounds
with stateful λSSA block iteration. The tree specialization uses the
[erasure theorem](../../../../SSA/Isotope/LambdaSSA/Semantics/Erasure/WeakTree/Thms.lean)
and the [Forth event fold](../../Denotation/Tree/Thms.lean).

## Examples and checks

The [examples](Examples/Thms.lean) prove an infinite request loop whose
next operand is the previous reply, a silently diverging loop, and a
visible invocation followed by abort. They distinguish the executable
fault from the minimal reply relation. The compiled countdown on input
`n` preserves its caller's stack and advances the world by `n + 1`.

```sh
lake build --wfail +Silmaril.Calculi.Forth.Control.Denotation.Thms +Silmaril.Calculi.Forth.Control.Denotation.Examples.Thms
make check CHECK_TARGETS="+Silmaril.Calculi.Forth.Control.Denotation.Thms +Silmaril.Calculi.Forth.Control.Denotation.Examples.Thms"
lake env leanchecker --fresh Silmaril.Calculi.Forth.Control.Denotation.Examples.Thms
```
