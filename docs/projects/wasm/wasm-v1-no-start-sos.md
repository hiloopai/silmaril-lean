# Native V1: real preparation, no-start instantiation and entry

Continuation of [the structured return slice](wasm-v1-frame-return-sos.md).
Public API: [NoStart/Thms](../../../Silmaril/Wasm/V1/SOS/NoStart/Thms.lean).
This increment uses the existing executable native `prepare?` and relational
native `Instantiation` directly, not a Core adapter or invented entry state.

## Inspected entry boundary

[V1 Execution/Instantiation](../../../Silmaril/Wasm/V1/Execution/Instantiation.lean)
provides allocation, constant initializers, segment resolution/bounds checks,
segment application and start-address lookup in `prepare?`. Its `Instantiation`
adds declarative module validity, import matching and finite execution of the
prepared start. It also has a separate divergent-start predicate. The native
`invoke` embedder entry exists separately; it is not reachable from instantiation
and must not be silently substituted for a start.

The chosen slice is **all import-free modules without a start**, with an explicit
`Validation.ModuleValid m` hypothesis for successful relational correspondence.
Validity is not claimed to be an executable check. No arbitrary caller imports
or host behaviors are admitted: the import list is fixed to `[]`, and this slice
never calls the host. The theorem is parametric in the unused host relation and
raw input store; no store well-formedness claim is made.

## Exact contract

`prepare` checks `m.imports.isEmpty && m.start.isNone`, then delegates unchanged
to native `prepare? before m []`. Its disjoint outcomes are:

- `admissionFailure`: imports or a start fall outside the chosen profile;
- `preparationFailure`: native preparation returns `none`, with no returned store;
- `ready p`: the **actual** native prepared store, module instance and start code.

`ready_iff` and `failure_iff` expose exact admission/preparation equations.
`failure_no_instantiation` proves preparation failure cannot produce any native
Instantiation result (including trap). This makes no embedder rollback claim.
A `ready` result without a validity proof is only preparation, not certified
instantiation.

For valid modules and `ready p`, `instantiation_iff` gives **both directions**:

```
Instantiation host before m [] after instance outcome
  iff after = p.store and instance = p.module and outcome = values []
```

No projection discards residual store or instance state. Native preparation owns
all allocation and segment writes, and its exact output is carried unchanged.
The proof derives `p.start = []` from the real preparation definition; native
empty-start Steps can only be reflexive. Thus native traps and nonempty return
results cannot arise from this no-start entry. No synthetic start is inserted.

`initial p` is exactly the native Instantiation configuration
`(p.store, Frame [] p.module, p.start)`. `initial_eq` fixes its exact state and
empty code. `run_sound` connects this real configuration to the previously
certified FrameTrap finite native trace, retaining the exact residual at every
fuel bound. `entry_return` proves any positive bound observes the void return
with exactly the prepared store and module frame. Zero fuel retains the initial
config and reports `fuelLimit`; fuel bounds observation, **not preparation**.
There is no claim that fuel exhaustion is divergence. No start execution or
nontrivial instruction trace is claimed in this no-start slice.

## Nontrivial allocation and failure controls

The test module proves a no-import/no-start module with an immutable i32 global
initialized to 42 is valid and prepares successfully over **any** input store.
The exact result appends one global, uses fresh address `before.globals.length`,
advances that frontier by one, and preserves the function/table/memory lists.
Its exact instance and actual initial configuration satisfy native Instantiation.

A second statically valid module has zero-page memory and a one-byte active data
segment. Native bounds resolution fails, the wrapper reports preparation failure,
and no native Instantiation outcome exists. Separate controls reject imports and
start requests at admission, distinguish zero from positive entry fuel, and
exclude native trap for the successful allocated-global example. This is real
preparation failure, not a fabricated trap or an invalid-module-only test.

## Verification and remaining frontier

Pinned fresh main: `a4a3093740dd078a78d82b71a4cf63b27a8307b3`.
No runtime/host/ToCore/default exports/dependency locks are changed. Existing
no-start allocation/instantiation rules supply the semantics; this opt-in layer
adds proof contracts only. No active native host-call PR was found on inspection.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS=+Silmaril.Wasm.V1.SOS.NoStart.Tests
```

Tests print transitive axioms for all seven public theorem boundaries and the
three nontrivial fixture proofs. Only `propext`, `Classical.choice` and `Quot.sound`
are allowed. Full local `make check` is not claimed.

Remaining: executable validity checking; imported modules and host compatibility;
real start-function invocation and its finite/trap/divergent behavior; connecting
such starts to result-bearing return traces; entry/export invocation after
instantiation; W2 transport to Lime1/Core with actual reflection hypotheses.
The existing `Instantiation` embeds `prepare?` as a premise: this iff does not
claim an independent allocation-rule presentation or unrestricted reflection.
