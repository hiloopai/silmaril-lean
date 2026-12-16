# Finite Core outcomes of resident Forth commands

The [resident engine](../../README.md) emits Core code from
[`Step.Cmd`](../Defs.lean). Use [`Step.Reflection.Thms`](Thms.lean) to reason
backwards from a finite run of that code, or forwards from a plan outcome.

| Theorems | Comparison |
| --- | --- |
| `cmd_iff`, `cmd_exits` | A safe command and its selected plan |
| `step_iff`, `step_exits` | The emitted instruction dispatch and `stepPlan` |
| `basic_iff`, `basic_exits` | All eight [basic operations](../Command.lean) and [`Basic.denotes`](../Execution/Defs.lean) |
| `depth_iff`, `pc_iff`, `peek_iff` | Exact read-only results, with matching exit theorems |

The comparisons retain the final store, frame and Core result. They work for
every host and allocation profile. The proofs cancel [forced operands and
writes](Operand/Thms.lean), recover the actual [allocation outcome](../../Memory/Room/Thms.lean),
and invert each selected [Core conditional](../../../Core/Inversion/Structured/Thms.lean).
The reverse implication of each equivalence reuses [forward evaluation](../Execution/Thms.lean).

## Using the body theorem

For `basic_iff hm hr live hb ha hx`, resolve memory zero in the current frame
(`hm`), give the [byte representation](../../Memory/Defs.lean) of the image
(`hr`), show the live counts fit (`live`) and the bounds are valid (`hb`),
and identify the argument prefix in the locals (`ha`). The PC may be invalid.

Only a selected builtin needs `hx`. Its adapter must satisfy
[`Core.ResultExits`](../../../Core/Inversion/Exits/Defs.lean) at arity one.
For example, a bare branch to label zero could become a normal result inside
the dispatch even though it produces no such result in isolation. Traps and
throws are Core results and pass through with any effects already performed.

`basic_exits` supplies the exit condition for
[`Invocation.invoke_result_iff`](../../../Core/Entry/Invocation/Thms.lean).
Invocation also checks the number of returned values. These body theorems
alone do not prove termination, provider behavior, linking, or repeated calls.

## Checks

[Examples](Examples.lean) characterize both possible results of pushing
past the first page under the spec profile. They also cover invalid PCs,
missing indices, zero-extension of all-ones cells and selected adapters.

```sh
root=Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Examples
lake build --wfail "+$root"
make check CHECK_TARGETS="+$root"
lake env leanchecker --fresh "$root"
```
