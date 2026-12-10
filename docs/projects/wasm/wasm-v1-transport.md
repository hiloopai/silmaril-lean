# W2: real native prepared trap derivations through Lime1 and Core

This is bounded progress on **W2**, not another new W1 fixture and not W2
completion. It reuses [TrapStart](wasm-v1-trap-start.md)'s genuinely valid
import-free void starts with `n` nops followed by unreachable. The actual native
prepare?/allocation, invocation, source and administrative reductions, exact
trap result and Instantiation are predecessor proofs, not assumed execution.

Public API: [Transport/Thms](../../../Silmaril/Wasm/V1/SOS/Transport/Thms.lean).

## Existing interfaces inspected and reused

The public `Wasm.Versions.Thms` header exposes the retained adapter theorems;
no other topic's Proofs/Raw module is imported by the new contribution.

* `Lime1.Execution.Transport` defines V1 Config.toLime: map code in stored
  functions and administrative instructions/label continuations; preserve
  values, addresses and local/module frames. Step.toLime is lock-step.
  Steps.toLime and Diverges.toLime preserve finite and infinite native runs.
  Instantiation.toLime additionally transports native preparation/validation.
* `Versions.Lime1.Runtime.Defs` supplies the real Lime1-to-Core value, store,
  frame, administrative-code and Config.toCore maps. Invocation becomes a
  function reference plus typed call_ref, not a copied invocation instruction.
  The retained Step.toCore gives **TransGen** (one or more Core steps) under Sim;
  Steps.toCore/Diverges.toCore preserve traces, and Sim.result preserves results.
* The retained Instantiation.toCore is stronger than a bare function-body map:
  under InstantiationBounds it constructs an actual Core Instantiate, followed
  by Core Steps to the native result, with exact erased-store/module relations.
  Thus no missing interface or shared adapter change is required for this slice.

## General hypotheses and what is preserved

`step_lime` / `steps_lime` require the exact existing
`Runtime.HostSemantics.Compatible V1.Func.toLime src lime`: every actual source
host behavior is matched at its mapped store, with mapped returned store and
unchanged numeric results, or divergence. It is one-way compatibility, not
host determinism, totality or equality. There is no validation/store-WF premise
on this adapter's native Step/Steps transport.

`step_core` / `steps_core` compose both adapters. Their initial relation is
`CoreRelated a c := Lime1.Execution.Sim a.toLime c`. This includes:

* StoreWF: allocated function references in stored Wasm closures; memories fit
  32-bit bytes and representable Core maximum limits;
* ModWF of the current frame and allocation of every active administrative
  invocation/frame reference; and
* normalized Core configuration equals the mapped Lime1 configuration.

The exact `Lime1.Execution.HostCompatible lime core` premise requires source
hosts to preserve StoreWF and extend function allocation/type frontiers, and
matches source behaviors on any related Core store under erased-store equality,
translated arguments and returned numeric results/traps or divergence. It does
**not** require deterministic or total hosts. This is substantively stronger
than the raw host relation used by the prior W1 fixtures. In particular their
destructive host-store counterexamples are not silently included here.

Core uses Profile.spec. A native step yields a positive-length Core path, not a
single Core step or equal fuel usage. The generic divergence theorem preserves
an **actual infinite source trace** through both maps; it neither identifies
fuel exhaustion as divergence nor reflects arbitrary target traces.

## Actual prepared family, no target execution premise

`lime_trace` and `lime_instantiation` instantiate those adapters with the real
native nop-prefix trap proof over arbitrary raw input stores. `source_trap`
records `Behaviour.traps ∈ V1.Execution.behavioursOf` at the genuine prepared
entry, rather than comparing runners or just syntax.

For the concrete empty-input-store family, `empty_wf` proves the whole mapped
initial configuration's ConfigWF for every `n`. Its sole stored defined closure
references exactly the freshly allocated address zero, and there are no
memories. `empty_bounds` discharges every existing Core instantiation bound:
empty original store is WF, no defined globals, table/data/element/count bounds
vacuous. Validity/preparation are transported from the proved native module.
These are proved premises, not opaque setup assumptions hiding target execution.

`core_trace` constructs real Core Steps from the actual mapped native initial
configuration to singleton trap, retaining Sim to the native final state.
`core_trap` puts **Behaviour.traps** in the existing Core.behavioursOf observation
at that image entry. `core_residual` records exact erased-store and erased-frame
relations, plus exact singleton-trap code.

Independently, `core_instantiation` constructs **actual Core Instantiate followed
by Core Steps** and the same named trap observation, from the mapped original
empty store and real mapped source module. This entry need not be definitionally
the mapped native prepared entry: the existing instantiation bridge supplies
its own actual Core entry and relates modules/stores. `module_square` proves
that the module path V1→Lime1→Core is exactly the existing direct V1.toCore map.
No equality of the two initialization procedures is asserted without that bridge.

Concrete tests use native and Lime1 noHostCalls and an arbitrary Core host, with
all compatibility obligations discharged (there are no source host responses).
Thus the concrete family has no assumed host outcome or target run. Tests cover
zero/four nops, a positive-length mapped source invocation, exact Core
ref/call_ref entry spelling, actual Core instantiation, normalized final store,
and native/Core named trap observations. A dangling-frame negative control
shows ConfigWF is not automatic for arbitrary native configurations; unrelated
host relations fail the first compatibility condition. All prior success,
trap, host and defined-caller controls remain unchanged.

## Losses and remaining W2 frontier

V1→Lime1 preserves the numeric values and frame/store fields exactly except for
code translation; the new target native Instantiation is proved, not inferred
from code equality. Lime1→Core expands administrative calls and can add positive
steps. Sim normalizes CALL_REF type annotations and erases data/element segments
from stores/modules and declared global types in favor of current numeric value
types. `core_residual` promises equality **only after that erasure**, not exact
raw Core state, allocation history or step count. Numeric returned values and
trap survive Sim.result; this new concrete family certifies trap, not every
possible value profile. Core instantiation's module similarity allows erased
segment addresses. See the exact retained Sim and InstantiationBounds definitions.

This proves forward finite/infinite derivation transport under explicit domains,
and concrete agreement on the named **finite trap observation** at identified
behavioursOf boundaries. It does **not** prove equality of entire behavior sets,
reflection, all-outcome target uniqueness, or exclusion of extra target behaviors.
No inverse host contract or unrestricted target-to-source trace theorem is
asserted. In particular native no-divergence cannot be transported contravariantly
using these forward simulations. Full reflection on an actual store/host domain,
denotation-set agreement, additional result families and larger modules remain
open in W2. W1 is also not declared complete.

No synthetic comparison runner, shared ToCore/runtime/default exports, or
semantic/host definitions changed. This is an opt-in adapter client; the original
checkout remains untouched. Fresh base: installed #9979, `8f8f53cb5651`.

## Reproduce

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.Transport.Tests Silmaril.Wasm.V1.SOS.CallerStart.Tests Silmaril.Wasm.V1.SOS.HostStart.Tests Silmaril.Wasm.V1.SOS.TrapStart.Tests Silmaril.Wasm.V1.SOS.FamilyInversion.Tests Silmaril.Wasm.V1.SOS.NopFamily.Tests Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.Transport.Tests +Silmaril.Wasm.V1.SOS.CallerStart.Tests +Silmaril.Wasm.V1.SOS.HostStart.Tests +Silmaril.Wasm.V1.SOS.TrapStart.Tests +Silmaril.Wasm.V1.SOS.FamilyInversion.Tests +Silmaril.Wasm.V1.SOS.NopFamily.Tests +Silmaril.Wasm.V1.SOS.NoStart.Tests'
```

Seventeen API theorem boundaries have transitive allowed-only axiom audits.
These are focused local checks, not full local make check. An installed-module
verification should rebuild the four new modules after deleting their artifacts;
reusing dependency artifacts is not an all-dependencies cold rebuild.
