# Finite endpoints of structured Core instructions

Use [Thms](Thms.lean) to expose the run inside a Wasm block or conditional.
[Definitions](Defs.lean) and [examples](../../../../../Proofs/Wasm/Execution/Core/Inversion/Structured/Examples.lean)
use actual Core steps under an arbitrary profile and host.

* For an escaping branch or an explicit return, use `block_iff` or
  `if_iff`. Supply the resolved block type, exactly its arguments and
  an enclosing `LabelExit` at the endpoint. The theorem keeps the inner
  `LabelExit` explicit. Branch zero consumes this label. Positive depths
  propagate through it. A result qualifies via `LabelExit.result`.
* For `cond ++ [if]` with no block parameters, `guard_iff` first
  exposes the run of the condition, then the chosen arm at the resulting
  store and frame. `Guard` requires each finite stopped guard to yield a
  single i32. Zero takes the second arm. The guard can have multiple outcomes.
* Use `*_result_iff` when the body can leave its label only with a result.
  [`ResultExits`](../Exits/Defs.lean) permits traps, exceptions and
  internal jumps. The stronger `AtRest` contract classifies every
  non-stepping endpoint, including stuck code. `*_atRest` propagates a
  result and a predicate on the final store, locals and code.
* Under lower values and before arbitrary following instructions,
  `if_seq_inv` requires the no-parameter block type and a values-only
  `AtRest` contract **only on the chosen arm**. It splits any run to
  a non-stepping endpoint. `if_seq_iff` also composes the two runs.
  Use `*_stepsN` for a strictly smaller body or continuation in a
  finite-run induction. For an arbitrary values-only prefix
  `values_stepsN` gives a non-strict bound because the prefix may be empty.

These rules classify finite runs. Neither an endpoint nor termination
follows from an `AtRest` contract alone. In particular, an unhandled trap
in the condition does not satisfy `Guard`. Use the
[general sequence split](../../../../Abstract/HostCall/Thms.lean) for
prefixes that can fail. For an installed function or provider call see
[finite call reflection](../../Entry/Invocation/README.md).

```sh
lake build --wfail +Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured.Examples
lake env leanchecker --fresh Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured.Examples
```
