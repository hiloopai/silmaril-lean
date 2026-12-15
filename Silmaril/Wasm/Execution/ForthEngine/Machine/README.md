# Resident Forth as a list machine

This is the source-facing specification of the [resident engine](../README.md).
The [executable definitions](Defs.lean) import only the engine vocabulary.
They contain no memory addresses. Code is a list of raw opcode/immediate
pairs indexed from zero. Both stacks are top first. The program counter,
saved return addresses, operands and results are 32-bit cells.

## Control and reuse

`append` adds a raw pair. `enter` validates the new PC and clears only the
return stack. `peek` zero-extends a cell to 64 bits and returns all 64 bits
set for a missing cell. `reset` is the empty logical state.

`openStep` checks the PC, decodes the tag and dispatches the instruction.
A taken jump, call or return checks its destination before any change.
A conditional jump checks for a missing flag first. An empty return halts.
A call in the final slot can save a dangling return address. Attempting
that return faults. Signed division checks zero and quotient overflow.
The corresponding remainder at minimum signed integer modulo −1 is zero.

`step` completes one instruction with a returning handler. `run` repeats
until a nonzero status or the end of the budget. Budget exhaustion returns
the current state and zero status. `run_add` justifies splitting budgets
with a fixed environment. The [examples](Examples.lean) include recursive
factorial, Euclid's algorithm, restarting a resident program and crossing
the one-page limit with both code and data.

## Resources and external words

`Fits` checks three independent length bounds. It intentionally permits an
invalid PC or return address so that execution can report the fault.
`Bounds.growing` uses the memory32 maxima. The list interpreter's default
environment grants space and has no external words. For a single allocation
decision use `space pages permit`. It consults the growth outcome only
for missing pages and checks the memory32 limit. Slot counts exclude the
header. The shared [page rules](../Memory/Pages.lean) account for it.

`preflight` checks registration, input depth, output capacity and any
required growth, in that order. `Action.external` exposes arguments in Wasm
declaration order. Only the word index and arguments go to the provider.
Results are also in declaration order, with the last result on top.
The required output length is part of the returning handler's type.

The [operational relation](Spec.lean) rechecks registration in the
current provider world and allows a fresh growth decision at each step.
`Handles` distinguishes status returns, traps and exceptions with payloads.
On a trap or exception the provider world and allocated page count can
change. The logical state is unchanged. A provider with no finite reply
gives no completed transition.

The [preservation theorems](Thms.lean) cover arbitrary programs and
valid bounds. `Transition.valid` reestablishes the invariant for the next
call. The relation assumes a private VM. The provider has no access to
its code or stacks. These list-level guarantees alone do not establish a
Wasm provider's isolation, module validation or execution of emitted bytes.

## Agreement with command plans

[`Rep im s`](Image/Defs.lean) relates the four headers and live lanes of
the private image to the lists. It places no restriction on dead cells.
Together with `Fits`, it determines a unique logical state. The
[image theorems](Image/Thms.lean) cover the following boundaries.

* `stepPlan_agrees` compares `Step.stepPlan` with `openStep` for any
  environment. This includes invalid PCs, unknown tags and all 22
  instructions. The [emitter theorem](../Step/Thms.lean)
  `Step.stepCmd_plan` identifies this plan with the one selected by the
  balanced dispatch tree.
* For a local commit, `Agrees.accepted` gives the exact write sequence's
  postcondition. `Agrees.refused` gives the unchanged state and allocation
  fault. `Rep.live_iff` and `pagesAfter_commit` identify the page requirement
  from the largest live depth or program length, accounting for retained
  pages. The zero-based slot in the plan corresponds to a count of one more.
* Reset, append, push and enter have their own agreement and bounds
  theorems. Peek agrees including the 64-bit sentinel. The field `Rep.pc`
  and theorem `Rep.spNat` justify the remaining scalar observations.
* An external plan selects a word index. After successful preflight,
  `Rep.request_args` reads exactly the Wasm-order inputs and
  `Rep.request_commit` installs any correctly sized result. The latter
  takes the two recursion equations in `WritesDown` for the adapter's
  own result writer. `WritesDown.frame` preserves all disjoint slots
  and headers during result writes.

The [image examples](Image/Examples.lean) compare both machines through an
underflow, a corrective push, a successful retry and a halt. The bridge
works at the plan level. Applying it to a Core invocation also requires
that the reservation decision agree with the actual allocator, that the
Core body implement the plan, and that the provider preserve the private
VM through the call.

## Verification

```sh
m=Silmaril.Wasm.Execution.ForthEngine.Machine
make check CHECK_TARGETS="+$m.Thms +$m.Examples +$m.Image.Thms +$m.Image.Examples"
for root in Thms Examples Image.Thms Image.Examples; do
  lake env leanchecker --fresh "$m.$root"
done
```
