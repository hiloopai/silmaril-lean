# Installed Forth commands

[`exact_basic`](Thms.lean) relates an invocation of the installed Core
function at the current store to one operation on the list machine. It
covers reset, append, push, enter, peek, depth, pc and step. The
[session ABI](../Session/Engine/Defs.lean) supplies the export mapping.
The engine can use direct imports or a registered function table.

- `exact_basic.forward` constructs an invocation for each source answer.
- `exact_basic.backward` recovers a source transition for every actual
  finite invocation, including a trap or thrown exception.

Both directions give the same Core result and reestablish the
[representation](Defs.lean) for the next command. The concrete store
carries private engine bytes and any provider resources. The source
carries a program, two stacks, a PC, a page count, registration state
and an application-defined provider world. `step_iff` identifies the
source computation with [`Machine.Transition`](../Machine/Spec.lean).

## Allocation

At most one private-memory reservation occurs per command. A Boolean
choice suffices for nondeterministic growth. A deterministic profile
uses its oracle at the actual memory address, current size and growth
delta. In either case the declared maximum and memory32 limit apply.
Logical overflow and allocation refusal have different statuses.
Preflight may grow memory before calling a provider. A trap or throw
retains those pages and the provider's changes without consuming the
arguments or advancing the PC.

## Provider obligations

`Contract` requires preservation of the projection and invariant under
replacement of private memory. For each imported word, it relates
arity-correct calls and provider replies in both directions. Argument
and result cells use Wasm declaration order. Every finite provider call
must preserve the engine's memories and tables, retain the existing
functions, satisfy the result ABI, and restore the provider invariant.
This applies even to traps and throws. The matching is checked at the
store after reservation. Import signatures alone cannot establish this
contract.

The main theorem also requires valid logical bounds, either the empty
Core host or a host satisfying Core's typing contract, and the current
representation. It does not assume that providers terminate. It
preserves all effects visible through the supplied projection and
does not assert equality of unobserved store resources across runs.

For zero imports use `empty_contract P host hw` or `exact_empty hh hb hw`
with `hw : e.words = []`. The world is unit and its invariant is true.
`empty_invocation` proves that under a deterministic profile the answer
computed by `Machine.step` is attained, and every finite invocation
returns that answer and represents the computed post-state.

[Examples](Examples.lean) specialize the theorem to an unavailable word
and an exception with a changed provider counter.

```sh
make check CHECK_TARGETS='+Silmaril.Wasm.Execution.ForthEngine.Single.Examples'
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Single.Examples
```
