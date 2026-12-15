# Signed and unsigned Forth dictionaries

Link either [Core module](../../../../../examples/wasm-demos/forth-engine-providers/)
as `dict` to supply the same four
[import descriptors](../Words/Defs.lean). The module selects the interpretation
of the 32-bit cells. Neither provider imports anything, declares memory,
nor runs a start function.

| Index | Forth word | Core export | Stack effect, top on right |
|---:|---|---|---|
| 0 | `word-max` | `limit` | `( -- maximum )` |
| 1 | `assert` | `assert` | `( flag -- )` |
| 2 | `/mod` | `divmod` | `( dividend divisor -- remainder quotient )` |
| 3 | `quot` | `quot` | `( dividend divisor -- quotient )` |

Signed division truncates toward zero. For example, `-13 5 /mod` leaves
`-3 -2` with the signed provider and `3 858993456` with the unsigned one.
Dividing by zero, signed minimum divided by −1, and asserting a zero flag
trap. A nonzero flag succeeds. The maximum is 2³¹−1 or 2³²−1 respectively.

## Using the Lean API

Import [Defs](Defs.lean) for `table`, `module sx` and `w.spec? sx args`.
The spec takes arguments and returns values in Wasm declaration order.
An incorrect argument count yields `none`. A trap yields `some .trap`.

[Thms](Thms.lean) connects the [bytes](Bytes.lean) to the validated module
and the arithmetic spec to Core reduction.

1. `ready` instantiates the chosen module in any current store. The first
   address is the prior function count. `store_ok` preserves store validity.
2. `installed` locates the functions, `installed_of_prefix` keeps them
   available after further allocations and `resolveAll` checks names and
   signatures against the actual store.
3. `invoke_steps` gives a reduction for every accepted input at a matching
   Wasm function instance. `call_steps` gives the corresponding imported
   call for top-first Forth operands when the caller's function addresses
   start with the resolved imports. Both preserve the entire store on
   return or trap, so the same hypotheses apply again. The imported call
   also preserves the caller's frame.
4. With `SingleThreaded.profile` and `noHost`, `finishes_iff` identifies
   the unique terminal invocation and `not_diverges` excludes divergence
   for a matching arity. The reduction theorems apply to any profile and host.

These purity and termination guarantees concern the four provider bodies.
They do not follow from a signature check for arbitrary providers.
The [test client](../../../../../examples/wasm-demos/forth-engine-providers/client.wat)
is a runtime linking fixture.

## Checks

Run these commands from the repository root with WABT, Node.js and the pinned Lean toolchain.

```sh
examples/wasm-demos/forth-engine-providers/check.sh
make check CHECK_TARGETS=+Silmaril.Wasm.Execution.ForthEngine.Providers.Tests
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Providers.Tests
```

The script recompiles both WAT sources and compares the files byte for byte.
It instantiates the client with each provider, checks traps, signature mismatch
and division against JavaScript BigInt, and re-elaborates the
[Lean file identity and invocation examples](Tests.lean).
