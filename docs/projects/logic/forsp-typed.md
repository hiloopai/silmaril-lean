# Forsp stack types and denotational semantics

Simply typed Forsp programs terminate with the stack and bindings predicted
by a total function. Untyped Forsp has a separate interpretation that includes
recursion, effects and faults. Both results refer to the same
[core machine](../../../Silmaril/Calculi/Forsp/Thms.lean).

## Check the development

From the repository root, using the pinned Lean toolchain, run

```sh
lake build --wfail +Silmaril.Calculi.ForspTyped.Examples.Thms
lake env leanchecker --fresh Silmaril.Calculi.ForspTyped.Examples.Thms
make check CHECK_TARGETS=+Silmaril.Calculi.ForspTyped.Examples.Thms
```

Import [ForspTyped.Thms](../../../Silmaril/Calculi/ForspTyped/Thms.lean)
for both models or [Partial.Thms](../../../Silmaril/Calculi/ForspTyped/Partial/Thms.lean)
for the general core alone. Names below are relative to `Silmaril.Calculi.ForspTyped`.

## Simple types

A [derivation](../../../Silmaril/Calculi/ForspTyped/Model/Defs.lean)
`p : Code Γ s Δ t` specifies an initial and final binding history and two
finite stack shapes, top first. Its denotation has type

```lean
Env Γ × s.Meaning → Env Δ × t.Meaning
```

The model imports no machine. Environments, stacks and pairs denote products.
A function type `Ty.fn i o` denotes the full space of total functions from
`i.Meaning` to `o.Meaning`. Sequencing is composition. Thunk creation
captures the semantic environment. Calling the function threads the stack and
discards the body's final bindings. A function may consume, return or capture
another function.

| Source | Typing rule |
| --- | --- |
| Number or static quotation | Push an `Int64`, an atom, nil, a Boolean (`t` or nil), or a finite tree of quoted pairs. |
| `$x` | Pop a value and prepend a binding. Earlier bindings remain in the history. |
| `^x` | Fetch the newest binding without applying it. |
| `x` | Apply a function binding at its declared input shape, or push a passive binding. |
| `(...)` | Push a function with a typed body. The body's input can differ from the stack at creation. |
| `-`, `*`, `nand`, `<<`, `>>`, `eq` | Consume two numbers. Equality returns a Boolean. Binary arithmetic takes the second operand on the left. |
| `cons`, `car`, `cdr`, `cswap` | Pair the top value with the next, project a component, or conditionally swap two same-typed values. Components and alternatives may be functions. |

[Erasure and the logical relation](../../../Silmaril/Calculi/ForspTyped/Defs.lean)
connect derivations to core objects. `Code.erase` expands binding and fetching
to `quote x pop` and `quote x push`. `WellTyped` asserts the existence of
a derivation for a given object, allowing arbitrary source pair labels.
`Ref` prevents access past a shadowing binding, even of a different type.

### Guarantees and assumptions

- `fundamental` and `adequacy` apply to every derivation and related input.
  The unique finite outcome is successful. Both the resulting environment and
  stack represent `p.denote`. Input and output are unchanged. Allocation
  can advance the fresh-label counter.
- `type_safety` gives termination at the declared output shape. At **every**
  fuel budget execution has either finished or can resume to the same store.
  `prefix_run` also allows arbitrary remaining code and saved frames.
- `reference_adequacy` starts with the primitive environment, an empty stack,
  the reference labelling pass and arbitrary input. For open programs,
  `EnvRel` requires a related history above the primitive environment.
  A related function must be a concrete closure that terminates silently on
  every related input stack in every world and returns related results.
- `reference_ground_iff` and `ground_iff` give **equality** of the semantic
  result stack exactly when execution yields a representative. Ground stacks
  contain no functions, including inside pairs. `continuation_agreement`
  extends equality of higher-order denotations to ground observations after
  every compatible typed continuation. No equality of closure identities,
  full abstraction or definability of all mathematical functions is claimed.

### Restrictions

The type system is monomorphic and specifies whole stacks. It has no recursive
types, recursion rule or type inference procedure. The words in `reserved`
are `quote`, `push`, `pop` and the primitives in the table. Other names can
be rebound. The typed operations exclude I/O, tag, environment or stack inspection,
first-class primitives and identity tests on allocated objects. Numbers use
the core's wrapping and masked-shift `Int64` operations.

Quotation is static and contains only data. Quoted lists stay inert even when
they look like code. There is no rule for treating computed data as new code,
forming dynamic binding keys, or executing quoted primitives. Thunk bodies
are checked at construction. The formulation starts at core objects after
reader expansion and makes no parser or C memory-safety claim.

## Partial interpretation of the general core

[Partial.Defs](../../../Silmaril/Calculi/ForspTyped/Partial/Defs.lean) maps
stores to sets of finite outcomes, each a returned store or a fault with its
store. Given an interpretation of application, `interpret` folds the code
spine by sequential composition. A fault short-circuits the suffix.
`denote_append` requires a prefix ending at an instruction boundary because
a pending `quote` can consume the next block's first object.

`unfoldCalls` gives the recursive equations for lexical closure application
and all primitive replies, including forcing a value and computing dynamically
constructed code. `calls` is the intersection of the pre-fixed points under
pointwise inclusion. `unfold_mono`, `calls_fixed` and `calls_least` establish
monotonicity, the equations and leastness. The construction uses no fuel,
transition relation or continuation stack.

`Partial.adequacy` identifies this interpretation exactly with finite core
executions for **any** object, allocation rule and primitive relation on list
stores with decidable symbol equality. With nondeterminism this describes
possible finite outcomes. It does not distinguish stuck from divergent
branches or report infinite effect traces. For a total deterministic handler,
`Partial.executable` and `Partial.unique` give a partial function agreeing
with the evaluator, and `Partial.empty_iff_diverges` characterizes infinite
execution.

## Examples and sources

The [programs](../../../Silmaril/Calculi/ForspTyped/Examples/Defs.lean) and
[kernel checks](../../../Silmaril/Calculi/ForspTyped/Examples/Thms.lean)
compare the total model and reference runner on lexical rebinding (`[9, 42]`),
a returned function that runs its argument twice (`[20]`), both branches of a
user-defined conditional (`[22]`, `[11]`), and a pair carrying a closure
(`[7]`). `Examples.factorial_five` transports the core's recursive factorial
execution to the partial model, including the output `120`. Fixed-point
induction proves that the core's `($x ^x x) $w ^w w` has no finite outcome
for any input. It diverges and admits no typing from the empty context and stack.

Anthony Bonkoski's [Forsp article](https://xorvoid.com/forsp.html) and
[reference interpreter](https://github.com/xorvoid/forsp/blob/8b81fba32cb1036170f268f0b9131eddfdfecb65/forsp.c)
describe the language. The interpreter file has SHA-256
`76326dad40a25969c90054dcd97a50a908503c4409c29015f6a8248850bf32fc`.
The typing discipline and denotational proofs here concern the Lean
[reference profile](../../../Silmaril/Calculi/Forsp/Reference.lean).
