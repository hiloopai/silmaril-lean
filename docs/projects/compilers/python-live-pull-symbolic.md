# Actual successful range-pull SOS bridge

This opt-in C1 slice follows the no-write exhaustion bridge in #9781. It uses
the actual closure `Heap`, range cursor and generator frame, not #9741's
abstract stateless lookup service. No runtime/admission implementation changes.

## Judgments and correspondence

`Machine.LivePull.Step` has separate premises for a recognized range iterator,
`cursor.advance = some (value, next)`, the actual `Heap.write` of `next`, and the
real reply continuation's partial `Generator.Frame.write` of the incoming
integer value. Its label retains that exact reply. Its target retains the exact
reached heap and complete residual frame.

`Symbolic.LivePull.Thms` proves step iff derivation against independent positive
cursor/advance/heap-write/frame-write/step rules. `heap_delta` proves the selected
cell contains the next cursor, all other cell contents agree, and allocation
frontier, global writes and keyword owners are unchanged. `undefined_not_step`
rejects a success certificate when the frame write is undefined.

The heavier optional `Symbolic.LivePull.Runtime.Thms` connects to the actual
`Executor.performGenerator Preparation.ordinary`. `perform_iff` proves both
directions between its successful value response/reached heap and the explicit
recognized-cursor/advance/heap-write witnesses. `machine_iff` proves both
directions between the machine judgment and actual performer success **plus**
the partial continuation write, under suspension/waiting premises. Combined
with the public step/derivation iff, this is actual performer/positive-SOS
correspondence for this bounded successful slice.

`run_success` proves that the real runner continues with the exact reached heap
and residual frame. `frame_failure` proves that when the performer succeeds but
the frame write fails, the runner returns `.refused fault` with the **advanced**
heap. It does not roll the cursor back and is not an external `.failed` result.
These runner laws permit arbitrary performer state types and do not replace
host effects with lookup. The ordinary-performer correspondence is specifically
for the existing actual `Heap.write` implementation, not arbitrary Preparation.

## Kernel acceptance

```sh
lake build --wfail +Silmaril.Languages.Python.Symbolic.LivePull.Runtime.Examples
```

Examples start at cursor 4 of range `[4, 6)`. They prove the actual cursor cell
advances to 5, a different heap cell/global writes are retained, the integer 4
is stored in the actual frame and yielded by its real body, and the outer
pending suffix remains. A frame with an undefined slot instead returns
`.refused .badSlot` while retaining that same advanced heap and has no positive
success derivation. An invalid cursor heap makes the actual performer/runner
return `.failed .unsupportedPreparedCall` without an advance. All acceptance
evaluation is kernel reduction, not native evaluation.

## Limits

Single ordinary stock range live-pull success, plus explicit failure controls.
No allocation, compiler/source reachability, general dispatch/host-effect
correspondence, generic Preparation refinement, or fair global solver theorem.
Suspended frames are explicitly constructed; admission/reachability is not
proved. There is no claim of compiler-wide or full legacy SOS parity.
The exhaustion case remains in its own public header. All nontrivial proofs are
in same-topic proof modules; no runtime closure imports proof modules.

References: existing `Core/Closure/Executor/Defs.lean` (`performGenerator`),
`Core/Closure/Generator/Defs.lean` (`decide`, `run`, `Frame.write`), and
[Python generator iteration](https://docs.python.org/3/reference/expressions.html#generator-iterator-methods).
