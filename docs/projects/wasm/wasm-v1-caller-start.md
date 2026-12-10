# Native V1: actual defined start calling an imported host

Continuation of [direct imported starts](wasm-v1-host-start.md).
API: [CallerStart/Thms](../../../Silmaril/Wasm/V1/SOS/CallerStart/Thms.lean).

## Real module, allocation and reached host store

The valid module contains the void type, one import `env.start : [] → []`, and
one zero-local defined function whose body is `[call 0]`. Start is function
index **1**, the defined caller, not the imported function at index **0**.
Native declarative validity is proved, including call typing and actual start
lookup. This is structured-module certification, not a parser theorem.

`imports_iff` reuses the preceding native import-match characterization. The
embedder supplies positional `[func a]`; import names are metadata, not an
implemented name-based linker. Actual typed host lookup in the input store is
required. `prepare_exact` computes native `prepare?`, appending the defined
Wasm closure at `before.funcs.length`. Its module closure is the exact allocated
instance: singleton void type, function addresses `[a, fresh]`, all other fields
empty. Native imported lookup survives allocation, native defined lookup finds
the actual new closure, and the two addresses are distinct. Only the function
frontier advances by one; tables/memories/globals are unchanged.

Prepared initial code is `[invoke fresh]` under the actual outer module frame.
Native defined invocation creates the caller's frame and initial label. Native
`call 0` resolves through that real frame's module to **a**. Consequently the
host is called with the **allocated store**, not the original input store, and
empty arguments. A control host responding only on the original store cannot
produce Instantiation. Preparation alone still does not enforce ImportsMatch;
wrong imports remain distinct from execution behavior, as in the predecessor.

## Exact native host correspondence and administrative propagation

The existing native callout/Answer API is used at the actual nested host invoke.
`parked_step_iff` preserves every supplied host return and its exact reached
store/result through the real caller label/frame; it also preserves native host
divergence as a self-step at that nested invocation. No host totality,
determinism, typing, store preservation or extension is assumed.

For trap or empty-value return, the certified counted native trace has five
reductions: defined invocation, source call, host response, label propagation,
frame propagation. For trap, both labelTrap and frameTrap are actual native
reductions. Empty values use labelDone and frameDone. The final entire store is
the host-returned store (including changes on trap), outer frame is the actual
allocated module frame, and residual is exactly native result code.

`instantiation_iff` proves existing native Instantiation iff:

* the result instance is exactly the allocated instance;
* the actual host relation at the allocated store returns the exact reached
  store/result; and
* the result is trap or empty values.

This is an iff for **all finite native runs**, not just the exhibited trace.
Native prefix inversions reuse StartInversion; the counted witness uses
NopFamily.StepsN. Local call/label/frame inversions check all native constructors,
including redundant contexts, without assuming general Wasm determinism.
Reachability tracks actual host behavior at every residual. Arbitrary returned
stores may remove the imported function or allocated caller: after the host,
these cleanup rules perform no store lookup, so the exact store is retained.

## Minimal stronger contracts; unsupported cases are not erased

Raw invokeHost does not enforce declared return arity or store extension.
LabelDone accepts arbitrary values; **frameDone at arity zero does not**.
A raw non-empty value return therefore reaches a terminal **blocked frame**,
not a void Instantiation, trap, or divergence. `unsupported_trace` certifies the
four actual reductions to that frame even without a return-shape contract.
`frame_terminal_iff` characterizes this boundary exactly. A tested deterministic
non-void host has that reached block, no native Instantiation result and no
infinite native trace. This differs from the direct imported-start predecessor,
where no caller frame filters raw returned values.

`ReturnsVoid` constrains only returns at this exact reached call to trap/empty
values, without imposing totality or determinism. `contract_iff` shows it is the
exact condition excluding return-induced terminal frames. Under it,
`terminal_cases_of_void` leaves only no-response blocking or a real native result.
`ReturnsPost` adds an explicitly supplied pointwise predicate of the reached
store. `post_instantiation_iff` then removes the raw result-shape filter and
records that postcondition in the exact iff. Taking Post=True needs no store
hypothesis at all. To claim any preservation/extension property, a client must
supply it as the postcondition on actual returns; the proof does not synthesize
one from import typing. No global host soundness, totality, deterministic
behavior, or typed-store infrastructure is smuggled into these conditions.

Tests include a host that returns a trap with the **empty store**, destroying
both old and newly allocated function instances. Native Instantiation still
holds with that exact empty store. An explicit function-frontier preservation
postcondition fails for that host. This records unsupported preservation rather
than assuming away a legal native transition. A separate changed-globals fixture
exercises the stronger postcondition for exact reached-store equality.

## Divergence, blocking and fuel

`divergence_iff` and `instantiation_diverges_iff` equate actual infinite native
traces with an explicit divergence outcome of this reached host call. A host
with no outcomes is parked/blocked at the nested invocation after two native
reductions; it is neither trap nor divergence and has no Instantiation result.
`raw_terminal_cases` exhaustively characterizes every finite terminal residual:
no host response, returned non-void frame block, or exact supported native result.
Only ReturnsVoid excludes the second case. Mixed fixtures allow successful
return, changed-store trap and divergence together. No unique successor or fixed
maximal-path length is asserted for an arbitrary host: divergence self-steps can
precede an allowed return, as characterized in the preceding direct-host API.

The optional selected-response runner requires predecessor ReplyMatches at the
allocated store for native soundness; it is not an evaluator for arbitrary Prop
relations or proof of host determinism. `none` requires proof of **no** outcome,
while `some out` selects one allowed outcome. Two attempts reach the host but
remain fuelLimit; a third can observe noResponse. A supported response completes
all five reductions at fuel five but remains fuelLimit; fuel six observes
returned/trapped. Non-void response reaches blocked frame at four and observes
blockedArity at five. Selected explicit divergence consumes finite fuel by real
self-steps. Infinite execution is proved by native trace iff, never inferred
from exhaustion. Every stop retains the exact phase, store, frame and residual.

## Reproduction and frontier

Fresh isolated main base `c29ffb3809`. No shared semantics/host/runtime, ToCore,
default export, or dependency-lock edits; original checkout untouched. No
competing native-caller-start work was identified in the inspected open PR list.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.CallerStart.Tests Silmaril.Wasm.V1.SOS.HostStart.Tests Silmaril.Wasm.V1.SOS.TrapStart.Tests Silmaril.Wasm.V1.SOS.FamilyInversion.Tests Silmaril.Wasm.V1.SOS.NopFamily.Tests Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.CallerStart.Tests +Silmaril.Wasm.V1.SOS.HostStart.Tests +Silmaril.Wasm.V1.SOS.TrapStart.Tests +Silmaril.Wasm.V1.SOS.FamilyInversion.Tests +Silmaril.Wasm.V1.SOS.NopFamily.Tests +Silmaril.Wasm.V1.SOS.NoStart.Tests'
```

Twenty API theorem boundaries have transitive allowed-only axiom printouts.
These are focused checks, not a claim of full local make check.
Remaining: arbitrary defined bodies, multiple/nested calls, richer host
result/store-typing contracts, name-based linking, general import effects, W2
transport and unrestricted reflection. This contribution remains opt-in.
