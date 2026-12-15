# Finite sessions of direct canonical lifts

[Theorems](Thms.lean) compare a list of named calls in the Component
reference machine with Core invocations. Both sides start from one
[ready configuration](../Defs.lean). The observation is the entire list
of Component outcomes and the final shared Core store. Every next call
uses the previous configuration, including changes to memory, globals
and tables. Names and arguments may vary between calls.

- `Bound.ofBoundary` checks the name, lift address, signature and
  lowered arguments once. Only store well-formedness must be renewed.
- `call_iff` and `run_iff` construct and reflect finite observations.
  `ready_after_run` permits a client to select later calls using earlier
  replies. No determinism or totality premise is needed.
- Negative status values are normal returns. Core traps, uncaught
  exceptions and rejected result lifts lock the instance. `no_next`
  excludes any further named call even if its id or export changes.

The [packed Forth example](../../../ForthVM/Linked/Session/Thms.lean)
instantiates the imported increment dictionary once. Stack underflow
returns −2. The next call applies the word twice and returns 12.

The scope is one owner, synchronous default canonical options, typed
float-free direct arguments (at most 16 flat parameters), and at most
one flat result. All functions in the shared store must be Wasm bodies,
including linked providers. This comparison concerns finite replies.
It does not assert termination, equivalence of internal traces,
correctness of a host callback, or validation of a binary.

```sh
lake build --wfail +Silmaril.Wasm.Component.ForthVM.Linked.Session.Thms
lake env leanchecker --fresh Silmaril.Wasm.Component.ForthVM.Linked.Session.Thms
```
