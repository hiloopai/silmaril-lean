# Finite Core call and body reflection

Import [Thms](Thms.lean) and open `Silmaril.Wasm.Execution.Core.Entry.Invocation`.
These laws operate on [Core steps](../../Step.lean), the actual
[`invoke`](../../Instantiation.lean) and [`Entry.Finishes`](../Defs.lean).
For a direct call, supply the module's function address at the call index,
the function instance at that address in the **current** store, the expansion
of its type and the argument count. Values are in Core declaration order.

* `call_iff` identifies the exact terminal store and result and recovers
  the caller frame. `callRef_iff` starts at a resolved function reference
  and accepts either call annotation. A table lookup and cast need their own
  proof before applying this law to `call_indirect`.
* `call_seq` inserts a particular invocation under any lower values and
  before any continuation. `call_seq_iff` also splits such a run. Supply
  [`PastCall`](Defs.lean) at the endpoint. Results, branches and returns
  satisfy the test, including branches with dead code after them.
  `call_stepsN` gives a strictly shorter continuation for induction through
  a loop. The same laws exist for `callRef`.
* `continuation_iff` keeps the lower values on success. At an endpoint
  that cannot step, a trap or exception discards them and skips the
  continuation, preserving the callee's **post-call** store.
* `invoke_body_iff` exposes the bare body of an installed Wasm function
  in its actual module with argument and default locals. It follows
  [label and frame exits](../../Inversion/Defs.lean), including explicit
  returns, branches and tail transfers. `invoke_of_body` lifts one
  right-arity body result. `invoke_result_iff` gives the converse under
  [`ResultExits`](../../Inversion/Exits/Defs.lean), which only constrains
  reachable exits of the function label.

These are equalities of finite behaviors for arbitrary profiles and hosts.
No uniqueness, successful growth, host termination, private-memory
preservation or rollback is assumed. Validation, argument typing,
linkage, and progress or divergence are separate obligations. For repeated
use, establish the current-store premises again after each observation.

[Examples](../../../../../Proofs/Wasm/Execution/Core/Entry/Invocation/Examples.lean)
show two different outcomes of one call site and a return across dead code.
For a region-level alternative see
[`Cfg.Region.call_seq_result`](../../../../Cfg/Region/Thms.lean), which
infers the argument split and follows tail transfers in the same caller frame.

```sh
lake build --wfail +Silmaril.Proofs.Wasm.Execution.Core.Entry.Invocation.Examples
lake env leanchecker --fresh Silmaril.Proofs.Wasm.Execution.Core.Entry.Invocation.Examples
```
