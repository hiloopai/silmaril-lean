# Calling imported words from resident Forth

Use [`Builtin.body b ws registered`](Defs.lean) as the external expression of
[`Step.stepBody`](../Step/Defs.lean). Give the enclosing step function
`Builtin.locals`. The [checked assembler](../Module/Build/Defs.lean) puts [word imports](../Words/README.md) and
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

## What the proof covers

[Source.steps_iff](Source/Core.lean) characterizes every finite Core
result of the generated adapter in the current store. Its source is the
[list machine](Source/Defs.lean). The source computes the checks, arguments,
result stack, PC and byte writes from the logical state. It invokes the
resolved provider in the reserved store. [Source.transition_iff](Source/Thms.lean)
connects this relation to `Machine.Transition`. The comparison keeps the
entire store, caller frame and returned status, trap or exception address.

The theorem needs a represented, live machine within valid bounds, an
external instruction, one scratch local and [linked imports](Effect.lean).
To reflect all finite outcomes, [Conforms](Invoke/Defs.lean) requires every
reached provider return to have the declared result shape and every finite
invocation to preserve existing functions and the VM's memories and tables.
The forward theorem needs only one such outcome. Neither direction requires
deterministic growth or a deterministic host. These are finite-result
theorems. They do not establish that an arbitrary provider terminates.

* [Source.Executes.preserves](Source/Thms.lean) carries representation,
  linkage, registration, page count and the declared maximum into the next
  command. `Executes.failed` shows why logical state survives errors.
* [Source.Allocation](Source/Allocation.lean) connects a physical grant or
  refusal to an admissible source policy and specializes to a fixed oracle.
* [Builtin.steps_iff and exits](Thms.lean) work with the image-level
  [effect](Effect.lean). They also show that no branch, return or tail
  call escapes the adapter into the enclosing interpreter.
* [Invoke.providers_conform](Invoke/Providers.lean) discharges the provider
  contract for both [packaged dictionaries](../Providers/README.md).
  `provider_finishes_iff` identifies the arithmetic result or trap and
  unchanged provider store for every profile and host.

The proof uses [balanced dispatch](Dispatch/Thms.lean), [structured guards](Guard/Thms.lean),
[arbitrary argument slices](Read/Thms.lean), [result placement](Write/Thms.lean),
[header commits](Commit/Thms.lean) and [Core invocation](Invoke/Thms.lean).
It covers the inline external instruction. Assembly, the surrounding step
function, loops and Component lifting have their own proofs.

## Checks

See [source examples](Source/Tests.lean), [Core calls with trap recovery](Invoke/Tests.lean)
and the [Forth guide](../../../../../docs/projects/forth/README.md).

```sh
make check CHECK_TARGETS=+Silmaril.Wasm.Execution.ForthEngine.Builtin.Tests
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Builtin.Tests
```
