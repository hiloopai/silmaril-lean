# Repeated calls to a resident Core instance

[WebAssembly Core](https://webassembly.github.io/spec/core/exec/modules.html)
invokes a function in a store. This library keeps one module instance and
passes each resulting store to the next named invocation. A client can load a
program, run it, inspect it and issue another request without instantiating
again. The framework is independent of the program and memory representation.

| API | Contract |
| --- | --- |
| [Defs](Defs.lean) | `Loaded` packages validation, import typing, successful Core instantiation and start, and store validity. `Call` checks named lookup and `InvokeOk` and requires `Entry.Finishes` for any admitted reply. |
| [Thms](Thms.lean) | `Exact.runs` lifts a two-way simulation to all finite request sequences. `Exact.comp` composes state relations. `Run.append_iff` splits a session at any client boundary. |
| [Exec](Exec.lean) | `call?` and `run?` thread the store. `trace?` also performs checked startup. |
| [Adequacy](Adequacy.lean) | From a valid store, `run_iff` identifies finite host-free Core sessions with successful computations at some common per-call fuel. `trace?_sound` certifies the loaded instance and trace. |
| [Examples](Examples.lean) | Checked start, multiple exports, traps, throws, malformed requests, stateful recovery and growth retries. |

## Proving an interpreter correct

Choose a source transition independent of the Core body. Relate its state to
the current store, including installed code and any private memory or table
invariants. Use `view` to encode requests and observe the raw reply and
post-call store. Prove the representation initially and re-establish it at
every reply, including on errors.

* Use `Call.of_steps` or `Call.invoke` with a proof for the actual exported
  function. `Call.admitted_iff` gives the converse boundary.
* At a fixed oracle and with no host transitions, `Exact.of_forward` and
  `view_unique` suffice for a total source. For partial commands,
  `Exact.of_runs_or_diverges` instead accepts a proof of Core divergence in
  the cases without a finite source answer. Alternatively prove both fields
  of `Exact` directly, including at nondeterministic profiles.
* Apply `h.runs.forward` and `h.runs.backward` for matching reply lists with
  related final states. `h.runs.observes_iff` compares predicates that agree
  on related states. This retains the invariant needed for another session.

## What the client observes

Arguments and results use Wasm declaration order. A missing export or invalid
arguments produce `.rejected` with the original store. An engine status is an
ordinary value. A trap or throw returns the actual changed store. The client
may issue another Core request even after a trap. This rule makes no claim
about re-entering a component. An admitted invocation that diverges or blocks
has no finite reply. A short executable budget also produces `none`.

`Loaded.permitted` and `Run.permitted` preserve the same instance, stores
and replies at either specification profile with default relaxed choices.
This is inclusion. In `Examples.permitted_retry`, Core can refuse growth
within the declared limit and then allow it from the very same store.
`Examples.no_fixed_oracle` rules out both calls there under one fixed oracle.
Store extension preserves typing and allocated addresses. A provider's
noninterference with private engine state requires a separate proof.

## Run the examples

```sh
make check CHECK_TARGETS="+Silmaril.Wasm.Execution.ForthEngine.Session.Examples"
```

```lean
import Silmaril.Wasm.Execution.ForthEngine.Session.Examples

open Silmaril.Wasm.SingleThreaded Silmaril.Wasm.Execution
open ForthEngine.Session
#eval trace? neverFail 100 100 (ForthFunctions.Examples.input false) Examples.queries
```

See the [Forth project](../../../../../docs/projects/forth/README.md) and
[Wasm-backed Forth primitives](../../ForthFunctions/README.md).

## Application to the packed Forth interpreter

[Linked.Defs](Linked/Defs.lean) uses the
[packed instruction semantics](../../ForthLinked/Spec.lean) as its source.
The [session theorems](Linked/Thms.lean) compare it with calls to the real
`eval` export. `sound` allows any profile and a host that keeps existing
functions. At a fixed oracle without host transitions, `witnessed_iff`
needs only the calls reached by the source trace. `sessions_iff` and
`completes` cover every list of inputs when the supplied word always has
a finite result and restores its invariant even on a trap or throw.

The contract is proved for the increment, double and
[counter](Linked/Counter.lean) providers. The [counter theorems](Linked/Examples.lean)
include both module instantiations and all packed input lists. The concrete
trace traps after incrementing the global, returns −2 for an underflow
without invoking the provider, then returns 12 after two more increments.
The final counter is three. This application retains the original limit of
eight program digits and two stack cells per evaluation.

```sh
make check CHECK_TARGETS="+Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Examples"
lake env lean -DwarningAsError=true Silmaril/Wasm/Execution/ForthEngine/Session/Linked/Examples.lean
```

The second command re-reads the [counter binary](../../../../../examples/wasm-demos/forth-linked/counter.wasm).
Lake does not track changes to files read by `include_bytes`.

```lean
import Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Examples

open Silmaril.Wasm.SingleThreaded Silmaril.Wasm.Execution
open ForthEngine.Session Linked
#eval (run? neverFail 500 (ForthLinked.modInst 0 1) (Counter.store 0)
  (Counter.queries.map encode)).map Prod.snd
```

## Resident Forth commands and control flow

[Engine.Defs](Engine/Defs.lean) exposes the ten regular commands and the
optional initializer. `Cmd.basic` accepts a `Step.Basic` command.
`Cmd.encode` supplies the export name and arguments in declaration order.
`run` takes an unsigned i32 budget. `drive` has no budget. The module's
function indices start after its imports. Its fresh function addresses start
after the existing functions in the store.

* [Invocation](Invocation.lean) restores the empty caller frame in the
  exact store-bearing outcome of a named activation.
* [Engine.Loops](Engine/Loops.lean) derives the required step signature
  and result classification from Core typing. `run_iff` and `drive_iff`
  compare the actual loop exports with the call-counted
  [loop semantics](../Run/Spec.lean). `slice_iff` permits an arbitrary
  bounded slice followed by a fresh drive activation if the slice pauses.
* [Engine.Thms](Engine/Thms.lean) lifts an independent semantics of basic
  commands through both loops and client calls. `direct_iff` needs no
  contract on the installed step function. Its basic commands are Core
  invocations. `lift_exact` also transports an independent state relation
  given correctness of the basic commands and the optional initializer.
* [Engine.Examples](Engine/Examples.lean) runs the
  [stateful loop fixture](../Run/Examples/Defs.lean) through a pause, halt,
  negative status, trap and a later call.

These loop theorems apply to any Core profile with host transitions disabled
or a type-preserving, progressing host satisfying `HostOk`. They identify
finite outcomes without requiring a finite answer to every request.

```sh
make check CHECK_TARGETS="+Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Examples"
```

```lean
import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Examples

open Silmaril.Wasm.Execution.ForthEngine.Session
#eval trace? Silmaril.Wasm.SingleThreaded.neverFail 16 256 Engine.Examples.input
  (Engine.Examples.commands.map Engine.Cmd.encode)
```

## Emission, entry and registration

[Engine.Startup](Engine/Startup.lean) connects a successful `Module.emit`
and named word resolution in a well-typed store to exact binary read-back,
a loaded instance, and the [prepared state](Engine/Prepared.lean).
`prepared` also applies to any successful load of the built module.
There is no start function. In registered mode, word slots start null.
`Prepared.initialize_iff` identifies the full post-store of the first
named call. `repeated_init_iff` proves that every positive number of
consecutive calls to that export has the same effect as one. Direct mode
rejects initialization without changing the store.

[Engine.Requests](Engine/Requests.lean) proves that the command grammar
and mode describe all admitted requests. A wrong name, arity or value
type produces a rejection before entry. `Interface.after` preserves the
bindings through any completed call. `engine_exact` lifts a basic-command
simulation and an invariant preserved by installation. `client_exact`
extends the result to arbitrary [raw requests](Engine/Client.lean).

The [executable check](Engine/Smoke.lean) decodes the emitted bytes and
uses one instance per mode. It tests bad requests, repeated initialization,
an underflow, retry at the same PC, pause, halt and reset. The guards
compare all replies, including the i64 result of `peek`.

```sh
make check CHECK_TARGETS="+Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Startup +Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Smoke"
```

```lean
import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Smoke

open Silmaril.Wasm.Execution.ForthEngine.Session.Engine
#eval Smoke.exercise true
```
