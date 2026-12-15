# Calling imported words from resident Forth

Use [`Builtin.body b ws registered`](Defs.lean) as the external expression of
[`Step.stepBody`](../Step/Defs.lean). Give the enclosing step function
`Builtin.locals`. The assembler puts [word imports](../Words/README.md) and
their types first, in descriptor order, and validates the complete module.
Registered mode also needs the [private reference table](../Register/Defs.lean).
The packed VM is independent of this adapter.

Opcode 15 takes an unsigned, zero-based word index from the immediate lane.
A balanced tree selects the arm in at most 32 comparisons for a representable
dictionary. The image must contain the instruction and all live stack slots.
The depth must be within the configured limit.

| First failed check | Status |
|---|---:|
| Unknown index or uninitialized reference | −8 |
| Too few arguments | −3 |
| Result stack exceeds the logical bound | −4 |
| Memory cannot grow to hold the results | −7 |

The engine checks the depth before subtracting the input count. For a net
increase it compares the old depth with the limit minus the increase.
It reserves space before the call. A failed check leaves the store unchanged.
Sizes that cannot fit even on their own generate only the applicable errors.

The provider receives i32 arguments in declaration order, deepest first.
On return the engine writes results from the top down using one scratch local,
sets the new depth and advances the PC. A trap or throw skips that commit.
Already granted pages and effects in the provider's own store remain. For
reuse, the provider must preserve the engine's private resources even on
abrupt exits. A function signature alone cannot guarantee this or termination.

[Dispatch](Dispatch/Thms.lean) proves selection, depth, conditional typing
and forward Core reduction. [Read](Read/Thms.lean) and [Write](Write/Thms.lean)
prove the order of arbitrary slices and preservation outside the result area.
[Commit](Commit/Thms.lean) connects the byte writes, headers and scratch
frame to a Core reduction. See the [example providers](../Providers/README.md)
and the [Forth guide](../../../../../docs/projects/forth/README.md).

```sh
make check CHECK_TARGETS=+Silmaril.Wasm.Execution.ForthEngine.Builtin.Tests
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Builtin.Tests
```
