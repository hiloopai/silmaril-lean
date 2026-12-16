# Building a resident Forth engine

Import [Module.Build.Defs](Defs.lean) for the runtime API. Program and
stack contents are supplied later by calls to the [Core exports](../README.md).

```lean
open Silmaril.Wasm.Execution.ForthEngine

def closed : Except String ByteArray :=
  Module.emit .growing

def linked (ws : Words.Table) : Except String ByteArray :=
  Module.emit ⟨120000, 60000, 60000⟩ ws true (some 32)
```

`Module.build` returns the validated Core syntax. `Module.emit` writes the
same syntax with the certified encoder. Both take the following parameters.

* `b` limits code length, data depth and return depth separately. Zero
  is allowed. `Bounds.growing` sets each limit to 2²⁸ − 1.
* `ws` supplies source names, Core module and export names, and i32
  input and output counts in slot order. [Word checks](../../Words/Defs.lean)
  reject malformed or duplicate names and duplicate import pairs. The
  source compiler handles reservations for syntax.
* `registered` defaults to false. Direct mode calls the imports.
  Registered mode adds a private table and a scalar `initialize()`
  export. Link the same imports before instantiation. A builtin call
  through a null slot returns −8. Initialization fills the slots from
  the linked imports and returns zero. Calling it again restores those
  references. This is a fixed dictionary, with no runtime rebinding API.
* `maxPages` defaults to `none`, omitting the declared maximum.
  A supplied maximum must be in 1..65536. The module starts with one
  64 KiB page. Code, data and returns use distinct lanes of the same
  records, with one record reserved for the header. A logical limit
  returns −4 (data), −5 (returns) or −6 (code). Refused growth returns
  −7 even if the logical bound permits the operation. Exhausting host
  resources outside Core's growth model is a separate failure.

Neither a table nor a memory crosses the Core interface. The module
has no start function. `enter` reuses resident code and data and clears
the return stack. `run(0)` pauses. `drive()` has no fuel bound and
may diverge, for example on a cycle that needs no new memory.

## What the proofs guarantee

* [Validation and read-back](Thms.lean). `emit_decode` identifies the
  decoded module with `engine b ws registered maxPages`, including every
  emitted instruction. `emit_encodes` gives the binary grammar judgment,
  `emit_valid` gives Core validity, and `engine_interface` proves that
  only functions are imported or exported. Generated functions declare
  at most one local, well within the decoder limit.
* [Instantiation](Ready.lean). For a successful build, `ready_iff`
  characterizes Core readiness by import compatibility in declaration
  order. `ready_unique` and `ready_allocated` identify the exact
  bindings and the fresh zero page of every ready instance. In registered
  mode the declarative segment has been dropped and `ready_registered`
  gives the fresh null table. `loaded_exists` uses the name resolver,
  a typed input store and Core's host contract to produce session entry
  evidence and installed Wasm providers.
* [Page limits](Limits/Thms.lean). A valid Core store extension preserves
  the declared maximum, including its absence. `limit_after_run` applies
  this to finite host-free sessions. Exceeding the physical ceiling
  forces refusal for every growth profile. Below the ceiling, a profile
  can still refuse a growth request. In deterministic host-free sessions,
  `push_after_run` proves the exact reply at either limit, given the
  representation of the current memory. The data limit takes priority.
  The whole store survives either refused push. This result does not
  assert that a program will reach the limit.
* [Concrete linking](Examples.lean). The kernel checks successful emission
  for both modes with the four-word [dictionary](../../Providers/Defs.lean).
  `Examples.link` appends the signed or unsigned provider and interpreter
  to a typed store and proves read-back and session readiness.

For general parameters, validation and encoding must succeed. The proofs
do not promise that a host can compile every signature or allocate every
representable module. Generation expands word signatures and emits code
for each slot. Limit descriptor sizes before accepting untrusted input.
Readiness does not certify a provider's effect on private state during
subsequent calls. Neither validation nor the layout theorem supplies
the operational semantics of the interpreter bodies.

## Checks

```sh
lake build --wfail +Silmaril.Wasm.Execution.ForthEngine.Module.Build.Examples
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Module.Build.Examples
lake build --wfail +Silmaril.Wasm.Execution.ForthEngine.Module.Build.Limits.Thms
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Module.Build.Limits.Thms
```

[Run the native regression](Native.md) to exercise the emitted binaries,
including repeated calls, recovery, recursive control and page exhaustion.
