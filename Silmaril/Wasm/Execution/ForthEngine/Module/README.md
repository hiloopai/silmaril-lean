# Resident Forth module assembly

For complete interpreter modules and bytes, use the [checked builder](Build/README.md).

[Assembly](Defs.lean) takes a [word table](../Words/Defs.lean), a body per
export and optional extensions. Each import receives its own type index.
For `n` imports the next four types are `() → i32`, `i32 → i32`,
`(i32, i32) → i32` and `i32 → i64`. There is one new memory32 with
minimum one page. No memory or table is imported. There is no start function.

| Function index | Export | Parameters | Result |
| --- | --- | --- | --- |
| n | reset | | i32 |
| n+1 | append | i32, i32 | i32 |
| n+2 | push | i32 | i32 |
| n+3 | enter | i32 | i32 |
| n+4 | peek | i32 | i64 |
| n+5 | depth | | i32 |
| n+6 | pc | | i32 |
| n+7 | step | | i32 |
| n+8 | run | i32 | i32 |
| n+9 | drive | | i32 |

The raw `assemble` constructor is useful for reasoning about syntax.
It neither checks widths nor validates code or extension exports.
An extension exporting memory or a table would break privacy.
Extra types start at `n + 4`, functions at `n + 10`, tables and
element segments at zero. Indices are absolute.

## From allocation to calls

[Instance contracts](Instance.lean) distinguish the function index
`n + e.ordinal` from the address `base + e.ordinal` in the store.
The latter uses the length of the store's function list *before*
allocation. Imported functions keep their original captured module.

[Theorems](Thms.lean) cover the following steps.

* `imports_eq` identifies the validated import vector with the exact
  word types expected by the resolver.
* `allocation_exists` constructs an allocation given valid extension
  indices. `allocated` recovers all ten bindings, the type prefix and
  the fresh zero page from a successful Core allocation.
  `ready_direct_iff` characterizes actual readiness without extensions.
* `Installed.invokeOk_iff` checks arguments in Core declaration order.
  `Installed.finishes` wraps body reduction with the call label and frame,
  keeping the final store, including on a trap or throw. `Installed.call`
  lifts a finished invocation back into a caller's frame.
* `Installed.after_invoke` preserves store typing and the ten bindings
  through any finite prefix of a typed invocation in a valid store with
  a conforming host. Memory contents, registration, and absence of
  reentry require separate invariants. A type check alone cannot
  establish these properties or prove that arbitrary supplied bodies
  implement an interpreter.

```sh
lake build --wfail +Silmaril.Wasm.Execution.ForthEngine.Module.Examples
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Module.Examples
```
