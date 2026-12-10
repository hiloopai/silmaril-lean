# Forsp core

Import `Silmaril.Calculi.Forsp.Thms` for the public semantics and proofs,
or `Silmaril.Calculi.Forsp.Reference` for executable Forsp. The core uses
only Lean's standard library. From the repository root, run

```sh
lake build --wfail +Silmaril.Calculi.Forsp.Thms +Silmaril.Calculi.Forsp.Checks
make check
```

## Programs and primitives

[Defs](Defs.lean) defines `Obj S D P` with independent types of names,
literal data and primitive indices. `Obj.list` builds a proper program.
Raw pairs can contain callable values and improper tails. The evaluator
checks each tail when reached. Data that should remain opaque, including
handles to host resources, can live in `D`.

| Object | In instruction position | As a forced value |
| --- | --- | --- |
| Symbol | Resolve and force its binding, except for the quote name | Push unchanged |
| Nil or pair | Push a closure capturing the current environment | Push unchanged |
| Literal data | Push unchanged | Push unchanged |
| Primitive | Push unchanged | Invoke the handler |
| Closure | Push unchanged | Enter its body with its captured bindings |

`Rules.quote` consumes the next form on the current spine and pushes it
unchanged. A binding cannot shadow this rule. Embeddings can reserve
`none` in `Option Name` for quote and use `some x` for every source name.
The reference reader expansions are `quote x push` for `^x` and
`quote x pop` for `$x`. The trailing words resolve in the current
environment, so rebinding either changes the expansion's behavior.

[Reference](Reference.lean) provides reusable `pushName` and `popName`
handlers. New bindings shadow old ones. A call restores the caller's
environment on return, retaining the callee's changes to stack and world.
[Examples](Examples.lean) defines `force`, `if`, `endif`, `Y` and `rec`
in Forsp. In particular `^if` passes the conditional closure as a value,
and recursion uses delayed self-application without cyclic environments.

A primitive receives a store and returns a new store with an `Action`.
`next` continues, `force v` applies a value, `compute body` executes
dynamic code in a local scope, and `fail e` reports an error with the
returned store. Explicit state such as memory, tables or an allocation
counter belongs in `Store.world`. The [host example](Checks.lean)
constructs code with `cons`, enters it, binds a local name and counts
requests in a separate state monad.

## Open transitions

[Machine](Machine.lean) returns a `Dispatch A` indexed by a single
`Carriers` record. Its fields are the types of symbols, data, primitive
indices, environments, stacks and worlds, in that order.
`Carriers.lists S D P W` selects the list representations. Two machines
may share carrier types and use different rules, operations or handlers.
Carriers require no laws. Execution uses the same operations as before.

```lean
module
public import Silmaril.Calculi.Forsp.Machine
open Silmaril.Calculi.Forsp

def pending (A : Carriers) (d : Dispatch A) : Option A.P :=
  match d with
  | .transition _ => none
  | .request op _ => some op
```

`dispatch rules cfg` is the common boundary for all three drivers.
`.transition out` includes suspension, success and faults.
`.request op rest` retains the unconsumed code. Supply the handler with
`cfg.store` and call `resume rest cfg.kont reply` to complete that step.
The two public equivalences `step_transition_iff` and `step_request_iff`
characterize these cases for arbitrary primitive relations. `dispatch_view`
and `resume_view` relate the boundary to list storage.

For an existing sum consumer, `(dispatch rules cfg).toSum` returns either
`.inl out` or `.inr (op, rest)`. `Dispatch.ofSum` is its two-sided inverse.
`d.map resultMap primitiveMap objectMap` transports the two branches and
respects identity and composition. The [alphabet maps](../ForspMaps/README.md)
prove that the machine commutes with this transport.

## What is proved

[Spec](Spec.lean) gives independent inductive rules over lists. Primitive
relations may be partial or branching. `Runs` counts transitions exactly.
Symbol resolution and application each cost one. Quote with its operand
costs one, as do each return and each error transition. `Within` permits
unused fuel only after a terminal result. A pure primitive is atomic.
Fuel does not bound host work inside a primitive.

The [theorem header](Thms.lean) exposes these contracts.

- `Step.single`, `Runs.append`, `Runs.save_more` and `Runs.returnTo`
  compose finite derivations under arbitrary caller frames.
- `step_iff`, `run_more_iff` and `run_terminal_iff` identify exactly
  the results of the [direct interpreter](Machine.lean) for a pure
  handler's graph. `run_add` and `runM_add` justify resuming with more fuel.
- `stuck_iff` characterizes a missing primitive reply. Errors are explicit
  terminal transitions. `Diverges` requires one consistent infinite path.
  For a total pure handler, `diverges_iff` equates this with suspension
  at every budget. One suspension alone is inconclusive.
- [Storage](Storage.lean) separates operations from laws about lookup,
  binding, push, pop and loading. `run_view_iff` applies to any lawful
  storage whose handler implements the list handler. `runArray_eq_run`
  covers arrays with newest entries at the end, including saved frames.
- [Effects](Effects.lean) specifies observations of a monad with external
  state. `runM_iff` proves soundness and completeness assuming the
  observation laws for pure and bind and local agreement on allocation
  and primitive replies. Instances cover `Id`, `Option` and `StateM`.
- [Interaction](Interaction.lean) runs local steps until a primitive
  request or stop. Each request carries a reply continuation.
  `runInteraction_eq_runM` proves agreement for lawful monads.
- `Examples.factorial_five` certifies an empty stack and the single output
  120 in exactly 607 transitions. `Examples.omega_diverges` proves that
  a program using ordinary bindings and self-application runs forever.

## Reference profile and boundaries

`Reference.start` accepts reader trees of symbols, Int64 numbers, nil and
pairs. It assigns a positive label to **each occurrence** of a pair in the
program, including quoted forms and thunk bodies. Repeated calls share
these static objects. Reading an input tree labels it on demand. Thunk
creation and `cons` allocate from the same increasing counter. Copies of
a value retain its label. `eq` compares symbols and numbers by value,
primitives by their unique setup index, and pairs and closures by kind
and label. Structural `BEq` on objects is separate from Forsp's `eq`.

For hand-built runtime configurations, use `Config.start` and maintain
consistent labels. Distinct allocated objects need distinct positive IDs
below `World.fresh`, including objects reachable through captures. The
default ID 0 is for structural models. Two unlabelled pairs would compare
equal under reference `eq`. The machine correctness results do not
require or establish a heap invariant.

The reference includes the ten core primitives and seven safe extras.
It records object I/O, materializes fresh environment and stack spines,
requires symbol keys, and retains the incoming store on a failed guard.
Snapshot contents preserve their labels, but snapshot cells do not expose
sharing with internal storage. Arithmetic wraps at 64 bits and shift
counts are masked. C memory addresses, pointer primitives, byte-level
I/O, resource exhaustion and undefined behavior are outside this profile.
The proofs relate the Lean interpreters to the Lean specification.
[Checks](Checks.lean) also contains reader-level cases for finite
comparison with C.

For programs that observe spine identity, the optional
[sharing profile](Sharing/README.md) preserves the identities of exposed
stack and environment cells, including tails and lexical captures.
Use `Sharing.runFile` for text input. The original entry points retain
the fresh-snapshot behavior described above.

## Sources

Anthony Bonkoski, [Forsp, a Forth+Lisp hybrid lambda calculus language](https://xorvoid.com/forsp.html)
(2024). The [article's C revision](https://github.com/xorvoid/forsp/blob/0c2a5c3eb5029b262b2696f89cc5f5bd9a8910e3/forsp.c)
and the [comparison revision](https://github.com/xorvoid/forsp/blob/8b81fba32cb1036170f268f0b9131eddfdfecb65/forsp.c)
have the same evaluator. The latter sequences the two reader calls
explicitly. Its `forsp.c` SHA-256 is
`76326dad40a25969c90054dcd97a50a908503c4409c29015f6a8248850bf32fc`.
See also the [reference factorial program](https://github.com/xorvoid/forsp/blob/8b81fba32cb1036170f268f0b9131eddfdfecb65/examples/factorial.fp).
