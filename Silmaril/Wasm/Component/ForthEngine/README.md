# A resident Forth engine as a Wasm component

[Emit](Emit.lean) packages the [Core interpreter](../../Execution/ForthEngine/README.md)
and lifts the methods of **one instance**. Load the program through
`append`, push the initial cells, enter the desired instruction address
and call `step`, `run` or `drive`. The client can inspect the stack,
resume execution, enter another definition, or reset the guest. Code,
stacks and the function table stay in Core. The
[packed components](../ForthVM/README.md) have a separate API.

## Packaging and imports

In `Silmaril.Wasm.ForthEngineComponent`, use
`wrap ws registered core : Except String ByteArray`. Supply the word
table, registration mode and checked Core bytes. The wrapper checks
descriptors, ordered Core imports, exported method indices, registration
mode and absence of a start. It validates the component, then encodes
it with the engine bytes unchanged. Memory bounds and any page ceiling
come from the Core module.

`providers ws` returns pairs of Component and Core module names.
Each distinct Core module name gets one Component import, `dict-0`,
`dict-1`, … in order of first occurrence. Each import is a **Core
module value** with the required typed function exports. The root
instantiates each supplied module once and wires its exports to the
engine. Forth names and Core names may differ. Word arguments and
results are i32 cells in declaration order, deepest first. A word can
have multiple results since it stays inside Core. The root needs no
host evaluator, linear-memory ABI, or externally supplied function
references.

## Exports

All parameters are u32. The binary uses the reference ABI's positional
parameter names `a` and `ax`. The table gives their meanings.

| Method | Parameters | Result |
| --- | --- | --- |
| `reset` | | s32 status |
| `append` | opcode, immediate | s32 status |
| `push` | cell | s32 status |
| `enter` | instruction address | s32 status |
| `peek` | index from top | s64, zero-extended cell or −1 |
| `depth`, `pc` | | u32 |
| `step` | | s32 status |
| `run` | instruction budget | s32 status |
| `drive` | | s32 status |
| `initialize` | | s32 status, registered mode only |

`initialize` installs the linked words into the private function table.
`run(0)` pauses and `drive()` has no instruction budget. A looping
program need not return. Status 0 means success or continuation and 1
means halt. Negative statuses are ordinary values. A caller can inspect
the guest and retry, including after a missing registration or a
refused allocation. A configured stack or code limit is distinct from
a failed allocation.

**A trap locks the entire Component instance.** The raw Core session
model allows another invocation against the post-trap store. The
Component reference machine forbids it, even for `reset`. The client
must instantiate a new component. Effects before a trap, including
provider state changes, are observable in the final shared store.

## Proof boundary

- [Binary](Binary/Thms.lean) proves that successful packaging produces
  valid P2 bytes containing precisely the specified Core module.
- [Surface](Surface/Thms.lean) derives the complete lift arena and
  named exports from start-free provider preparation, Core import
  resolution, engine preparation and entry lookups. Component validation
  and matching the supplied modules at the external linker are
  distinct from the runtime instantiation judgment.
- [Installation](Installed/Thms.lean) derives the named entries and
  types from successful assembly preparation and a static layout bound.
  Alternatively [`link?`](Session/Link.lean) checks the Core modules
  and returns a certificate. Linking makes no promise about the behavior
  or termination of a word.
- [`executes_iff`](Session/Thms.lean) constructs and reflects all
  finite named sessions from the deployed bytes. The observation is
  the reply list and **the actual final Core store**, including all
  private memories, tables and globals. Every enabled request of the
  correct arity is covered, including invalid opcodes and PCs.
  `Observations` ends at the first trap. The
  [generic session theorem](../Reference/DirectLift/Session/README.md)
  proves the lock and preservation of readiness after normal returns.
- At a fixed growth oracle `executes_iff_run?` gives an equivalent
  test using sufficient Core fuel per invocation. `transfer` lifts an
  independent exact Core representation theorem to the same observations,
  including postconditions on guest state.

These statements concern one synchronous component owner, direct integer
lifts and linked Wasm bodies. They do not establish equivalence of
infinite traces, preemption, correctness of an external Wasm runtime,
or a guest instruction invariant without a corresponding Core proof.

```sh
lake build --wfail +Silmaril.Wasm.Component.ForthEngine.Thms +Silmaril.Wasm.Component.ForthEngine.Checks
lake env leanchecker --fresh Silmaril.Wasm.Component.ForthEngine.Thms
```

## Run the checked interpreter

To generate Component bytes in Lean, import `ForthEngine.Emit` from
the Component region and `ForthEngine.Module.Build.Defs` from Execution.

```lean
open Silmaril.Wasm.Execution.ForthEngine Silmaril.Wasm.ForthEngineComponent

def package (b : Bounds) (ws : Words.Table) (reg : Bool) (pages : Option Nat) :
    Except String ByteArray := do
  wrap ws reg (← Module.emit b ws reg pages)
```

[Engine.Link](Engine/Link.lean) specializes startup to the checked
builder. `Link.closed_exists` needs just emission for an empty word
table. In either registration mode `Link.engine_exists` takes emission,
start-free provider preparation and word resolution. `resolve_words`
bridges the Core resolver when its dictionary agrees with the provider
frame. `Link.ready`, `Link.allocated` and `Link.unregistered` identify
the initialized store, private memory and fresh table.
[`Link.provider_exists`](Engine/Providers.lean) proves that either
arithmetic dictionary links for every emitted engine using its table,
including the typed two-result division word.

[Engine.Thms](Engine/Thms.lean) proves exact interpretation of those
bytes, including all finite calls, and `initializes_iff` for any positive
number of consecutive registrations. All return zero and the final
store differs from the fresh store only in the installed function table.

The [native exercise](../../../../examples/wasm-demos/forth-engine-component/check.sh)
builds five components and compiles [Forth source](../../../../examples/wasm-demos/forth-engine-component/resident.fth).
It validates the bytes with wasm-tools and calls the deployed functions
using Wasmtime's Component linker. With wasm-tools 1.263.0 and
`wasmtime==51.0.0` for Python, run from the repository root.

```sh
lake build --wfail +Silmaril.Wasm.Component.ForthEngine.Engine.Thms +Silmaril.Wasm.Component.ForthEngine.Engine.Checks
lake env leanchecker --fresh Silmaril.Wasm.Component.ForthEngine.Engine.Thms
examples/wasm-demos/forth-engine-component/check.sh /tmp/resident-demo
python3 /tmp/resident-demo/check.py
```

The optional argument names a new directory in which to keep the files.
The client loads compiled instruction pairs and enters named addresses.
It computes GCD via a two-result imported `/mod`, reuses the resident
code, exercises 8,192 nested calls, replaces the arithmetic dictionary,
and observes provider state across resets. The one-page variant drives
a growing loop until allocation fails. Checks cover every fault status,
a retry after registration, missing and mistyped modules, and a provider
trap that locks the Component instance. Native execution is test evidence.
The Lean session theorems use the reference machine.
