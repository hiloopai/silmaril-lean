# Forsp engine example dictionary

[Import table](Defs.lean) · [Linking theorems](Thms.lean)

Use `ForspEngine.Examples.table` with two Core providers. The table
reuses their descriptors in order. Each argument or result is an i32.
The last item in declaration order is the top of the stack.

| Slot | Source name | Core export | Stack effect in declaration order |
| --- | --- | --- | --- |
| 0 | `word-max` | `dict.limit` | → maximum |
| 1 | `assert` | `dict.assert` | condition → |
| 2 | `/mod` | `dict.divmod` | dividend, divisor → remainder, quotient |
| 3 | `quot` | `dict.quot` | dividend, divisor → quotient |
| 4 | `@` | `device.fetch` | index → value |
| 5 | `!` | `device.store` | value, index → |

The [arithmetic module](../../ForthEngine/Providers/README.md) selects
signed or unsigned division. A zero divisor traps. The
[device module](../../ForthEngine/Device/README.md) keeps its cells in
private memory across calls. Out-of-range indices trap.

`table_ok` checks the descriptors without additional reserved names.
`resolve_table` identifies the six addresses in any store where the
two named instances and their Wasm bodies are installed.
`resolve_appended` specializes this result to consecutive installations.
These theorems concern import resolution. The provider guides cover
validation, startup and execution of the individual functions.

From the repository root with the pinned Lean toolchain, run

```sh
make check CHECK_TARGETS=+Silmaril.Wasm.Execution.ForspEngine.Examples.Thms
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForspEngine.Examples.Thms
```
