# Running a resident interpreter

[Defs](Defs.lean) emits two Wasm functions around a direct call to a supplied
`() → i32` step function. The enclosing module supplies the type indices
and the step index. Both runners use a Wasm loop and one scratch local.
Neither accesses linear memory or calls a host scheduler. The same code works
for any interpreter with this step interface.

| Function | When it calls step | When it returns |
| --- | --- | --- |
| `run(fuel)` | While the unsigned i32 budget is positive | First nonzero status, or zero when the budget runs out |
| `drive()` | On every iteration | First nonzero status |

A nonzero status retains all 32 bits, including negative fault codes.
A trap or exception leaves the function with the store reached by step.
Running out of fuel leaves the interpreter ready to resume if step preserves
its invariant on zero. Neither wrapper rolls back a call. A nested provider
can itself run forever, even with a budget of one.

## Proof interfaces

[Spec](Spec.lean) defines `Executes call budget k s t r` independently of
the emitted instructions. It records the initial and final states and the
full Core result. The state type can be a logical machine or a Core store.
The count `k` includes the final call that halts, faults, traps or throws.

- [Budget](Budget/Thms.lean) bounds the count and proves that pausing consumes
  exactly the budget. `Executes.split_iff` splits a run into an early stop
  or a paused prefix followed by a bounded or unlimited suffix from that
  same state. Budgets here add in the natural numbers. A single Wasm
  invocation takes at most `2^32 - 1` units.
- [Reduction](Reduction/Thms.lean) constructs Core paths through the emitted
  bodies from actual direct calls, including infinite paths through infinitely
  many zero replies or inside a step. `Executes.simulate` lifts a simulation
  of single calls to repeated calls. The progress results explicitly require
  a possible answer at each ready state.
- [Hoare](Hoare/Thms.lean) proves safety and reflection of all finite results
  for the bodies and installed functions given a valid step specification.
  Only a zero reply has to restore readiness. A total step specification
  gives total correctness of bounded `run`. A specification may admit
  results that no actual step can produce.

## Binary regression

The [143-byte fixture](Examples/Defs.lean) increments a mutable global before
each reply. [Kernel checks](Examples/Thms.lean) establish decoding to the
emitted functions and module validity. Two sequences of checked export calls
exercise empty and exhausted budgets, resumption, a maximum unsigned budget,
halt, a negative fault and a trap that retains the last write. The executable
test has its own Core transition limit. The loop proofs have no such limit.

```sh
make check CHECK_TARGETS='+Silmaril.Wasm.Execution.ForthEngine.Run.Thms +Silmaril.Wasm.Execution.ForthEngine.Run.Examples.Thms'
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Run.Thms
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Run.Examples.Thms
```
