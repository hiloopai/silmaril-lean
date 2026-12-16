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

## Exact outcomes

[Reflection](Reflection/Thms.lean) compares the real Core invocations
with a sequence of calls to the installed step address. Use
`run_finishes_iff` or `drive_finishes_iff` for an arbitrary final
configuration, and `run_invoke_iff` or `drive_invoke_iff` when the empty
caller frame and result code are already explicit.

The wrapper must be installed with the indicated body and type on entry.
[`StepOK`](Reflection/Defs.lean) fixes the index-to-address lookup. At
every ready store, the address must hold a function of type `() → i32`.
Its finite results must be one i32, a trap or a throw. A zero must leave
a ready store. The evidence can be local to the interpreter instance.
There is no global determinism, typing or termination premise. A blocked
call may have no outcome.

The two `_invoke_diverges_iff` theorems classify possible infinite Core
runs. Bounded execution diverges exactly when a sequence of zero replies
reaches a divergent step before the budget runs out. Unlimited execution
also admits infinitely many completed zero replies along a single path.
Different choices by the same host can give both finite and infinite runs.

[Slicing](Slicing/Thms.lean) relates successive Core invocations, with
no intervening store changes. `run_slice_iff` combines two budgets when
their unsigned sum fits. `drive_slice_iff` allows a bounded prefix before
an unlimited suffix. `drive_chunks_iff` identifies all finite outcomes of
`drive` with repeated calls to `run` at any fixed positive budget.
It has no bound on the number of slices. The wrapper used after a pause
must remain installed. `RunAt.progress` and `DriveAt.progress` assume a
possible finite step outcome at each ready store.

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

## Examples

The [branching host](Examples/Branching/Thms.lean) can trap or return zero
at each call without changing the store. A positive budget permits both
pause and trap. From the same initial state, `drive` can trap or diverge.
This proof instantiates `StepOK` for every numeric profile.

The [143-byte fixture](Examples/Defs.lean) increments a mutable global before
each reply. [Kernel checks](Examples/Thms.lean) establish decoding to the
emitted functions and module validity. Two sequences of checked export calls
exercise empty and exhausted budgets, resumption, a maximum unsigned budget,
halt, a negative fault and a trap that retains the last write. The executable
test has its own Core transition limit. The loop proofs have no such limit.

```sh
root=Silmaril.Wasm.Execution.ForthEngine.Run
make check CHECK_TARGETS="+$root.Thms +$root.Examples.Thms +$root.Examples.Branching.Thms"
lake env leanchecker --fresh "$root.Thms"
lake env leanchecker --fresh "$root.Examples.Thms"
lake env leanchecker --fresh "$root.Examples.Branching.Thms"
```
