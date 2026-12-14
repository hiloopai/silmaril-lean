# Forth in Forsp

Two translations of [abstract Forth](forth.md) use the same
[Forsp transition system](../../../Silmaril/Calculi/Forsp/Spec.lean).
They answer different questions about the primitive set.
See the [shared core guide](../../../Silmaril/Calculi/Forsp/README.md)
for the reference profile and its limits.
For a handler that changes the world or retains the stack on failure,
see [effectful Forth in Forsp](../forth/semantics.md#run-effectful-forth-in-forsp).

| Source | Target | Guarantee |
| --- | --- | --- |
| Finite dictionary, literal cells, primitive operations, branches, arbitrary recursive calls | Shared Forsp machine with a typed primitive profile | Preservation and reflection of results, faults and divergence. At most five transitions per Forth step. |
| Literals and the nine stack words on arbitrary Forsp objects | Unmodified Forsp reference rules and handler, with ordinary stack-word closures bound in the initial environment | Stack or underflow agreement within `21 × length + 1` transitions. |

The first row includes every program produced by the text compiler. The
second establishes that ordinary lexical bindings suffice for the stack
operations. The two results make no claim of a translation to C or of
equivalence with every behavior of the reference interpreter.

## Dictionary calls and recursion

The [compiler](../../../Silmaril/Calculi/Forth/Embedding/Defs.lean)
produces a spine of Forsp objects. Literal cells are tagged as data. The
symbol types for dictionary names, the reserved quote symbol and the three
administrative primitives are disjoint.

| Source word | Emitted instructions | Transitions |
| --- | --- | --- |
| Literal | Self-evaluating data object | 1 |
| Call | Named symbol followed by `enter` | 5 on a hit, 1 on a miss |
| Primitive | Literal primitive object followed by `force` | 4 |
| Branch | Two thunks containing calls, followed by `choose` | 5 with a flag, 4 on underflow |
| Return or final halt | End of computation list | 1 |

For a branch these costs cover entering the selected thunk. Its call and
eventual return are separate steps in both machines.

The environment stores dictionary bodies as raw computation lists. Forsp
symbol resolution pushes the list without running it. `enter` takes the
list from the stack and asks Forsp to force a closure over the current
environment. Each call therefore sees the whole dictionary, even for
mutual recursion. `choose` forces one of the two lexical thunks created by
Forsp. `force` requests application of the top value. All calls, saved
continuations and returns use the shared machine.

A `Target.Implements` witness equates source lookup with first-match
lookup in the finite table, requires equal flag tests, and requires the two
primitive handlers to commute with tagging the stack as data. There are no
termination or call-graph hypotheses. `Target.lift` supplies the default
handler for any source primitive by unpacking its operands and tagging the
result. `Target.stack` instead operates directly on Forsp objects. The
integer dialect keeps its unbounded arithmetic and nonzero flag test.

### What the theorems compare

The [public statements](../../../Silmaril/Calculi/Forth/Embedding/Thms.lean)
include injectivity of `encode`, compatibility with appending code and
lookup, and the following execution results.

* `eval_iff` relates unbounded Forth evaluation to an exact relational
  `Forsp.Runs` derivation under the graph of the pure target handler. On
  success the entire store is fixed, including the original environment.
  On failure the store is discarded. Unbound dictionary names correspond
  to the source fault `unknown`. Primitive faults have dedicated encodings.
* `forward` and `backward` give the two budget bounds. The
  [implementation order](../../../Silmaril/Calculi/Forth/Embedding/Bounds.lean)
  expresses them as `target n ≤ source n ≤ target (5 * n)` for the same
  specification of successful stacks. Both increasing chains have top as
  their least upper bound. These bounds count transitions only.
* `diverges_iff` equates the existence of an infinite Forsp path with
  exhaustion at every Forth budget. `diverges_of_self_call` proves divergence
  when a word's body just calls itself.
* `interpret_iff` relates successful interpretation of a source string to
  successful compilation followed by Forsp execution. Both sides use the
  same text compiler. Parse errors happen before target execution.

This profile uses its own alphabets, a unit world and three administrative
primitives. Its numeric and flag semantics differ from the reference
profile's signed 64-bit numbers and truth symbol. It does not use the
reference reader, allocation identities, I/O or the Y combinator.

## Stack words in the reference profile

The [second compiler](../../../Silmaril/Calculi/Forth/Reference/Defs.lean)
quotes each literal and names each stack word. Its initial environment
extends the reference environment with nine closures whose bodies use only
`quote`, `pop` and `push`. For example, `DUP` has body `$a ^a ^a` and
`ROT` has body `$a $b $c ^b ^a ^c` in reader notation. Local bindings
disappear on return. Retrieval never forces the cell, even if it is a
primitive, a closure, or a symbol named `quote`.
The target spellings of `2DUP` and `2DROP` are `two-dup` and `two-drop`.
The pinned C reader treats a nonzero numeric prefix as a number.

[`Reference.bounded` and `Reference.eval_iff`](../../../Silmaril/Calculi/Forth/Reference/Thms.lean)
cover every input stack and world. The bound allows two transitions to
resolve and enter a word, at most six three-transition bindings or
retrievals, one return and a final halt. Success preserves the entire
ambient environment and world. Underflow is compared without the error
store. The code is represented directly as objects with structural labels.
No allocation or identity test occurs. The source name type is empty, so
this theorem covers neither user dictionary calls nor conditionals.
The pinned C executable aborts on short stacks. The Lean reference handler
returns a structured underflow fault.

## Check

```sh
lake build --wfail +Silmaril.Calculi.Forth.Embedding.Bounds \
  +Silmaril.Calculi.Forth.Reference.Thms +Silmaril.Calculi.Forth.Embedding.Examples
```

The [executions](../../../Silmaril/Calculi/Forth/Embedding/Examples.lean)
cover recursive factorial, mutual recursion, shadowing, faults, suspension
and a closure moved as data. For the reference distinction between
resolution, forcing and retrieval, see [xorvoid's article](https://xorvoid.com/forsp.html),
the [C evaluator](https://github.com/xorvoid/forsp/blob/8b81fba32cb1036170f268f0b9131eddfdfecb65/forsp.c)
and [stack-word examples](https://github.com/xorvoid/forsp/blob/0c2a5c3eb5029b262b2696f89cc5f5bd9a8910e3/examples/forsp.fp).
