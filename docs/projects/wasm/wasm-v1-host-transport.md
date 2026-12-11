# W2: actual directly imported host start

Opt-in API: `Silmaril.Wasm.V1.SOS.HostTransport.Thms`.
Uses the genuine [HostStart family](wasm-v1-host-start.md) from #9966; a defined
caller is unnecessary. No synthetic comparison runner or new module fixture.

## Domain and exact host policies

The module is the existing void type, import `env.start`, start index zero,
with no defined functions. The native input store contains exactly the supplied
void host function at address zero, carrier Unit/function (). Imports are the
actual positional singleton `[func 0]`; this is not name-based runtime linking.
Unlike the prior import-free slices the input store **cannot be empty**: the
resolved imported host must exist. No extra definitions, segments, globals,
tables or memories are allocated. Core profile is Profile.spec.

The source and Lime1 runtime hosts are the same exact policy, parameterized by
`R : Runtime.Result → Prop` and independently `D : Prop`:

* arguments must be empty;
* a returned outcome is allowed iff its reached store equals the input store
  and its raw native result satisfies R;
* a diverged outcome is allowed iff D.

The Core host is defined by explicit pointwise adequacy:

* arguments must be empty;
* a returned outcome is allowed iff its store equals the input Core store and
  its result is **exactly** q.toCore for some q satisfying R;
* a diverged outcome is allowed iff D.

`core_return_iff` and `core_diverged_iff` state this adequacy explicitly. Policies
need not be decidable, deterministic or total; there is no selected-reply runner.
R may allow void, trap, arbitrary nonempty numeric result lists or alternatives;
D may coexist with them. This slice does not allow store mutation. That is an
explicit restriction, not inferred host typing or implicit store extension.

## Adapter inspection and discharged contracts

V1→Lime1 Runtime.HostSemantics.Compatible is pointwise **forward** transport at
the code-mapped source store, with HostOutcome.mapCode. It carries neither a
converse nor generic host WF/extension obligations. `lime_compatible` discharges
it for the exact same-store policy at every store/outcome (axiom-free).

Lime1→Core HostCompatible contains:

1. returned replies preserve StoreWF and function-address/type extension
   StoreExt whenever their input is StoreWF;
2. every source outcome is matched by the Core host at **every** Core store
   whose erasure is the image of the source store, with mapped arguments and
   HostOutcomeSim. Returns preserve erased-store relation and translate results;
   divergence must be matched by divergence.

StoreWF covers saved Wasm module allocation and memory bounds. StoreExt preserves
all pre-existing function addresses/types. Both conditions are proved here:
same-store returns preserve them, and ListExt.refl proves function extension.
The Core match returns its *actual related Core input store*, not an unjustified
raw equality with the mapped source store. Divergence is matched explicitly.
All concrete host-store WF and Core instantiation size/noGlobals bounds are
proved. No hidden host determinism, totality, result typing or destructive-store
preservation premise is assumed.

Both adapter contracts are asymmetric and permit extra target outcomes. The
bidirectional results below rely on the **separate exact pointwise policy**,
not forward compatibility alone. No shared API edit was needed.

## Genuine Core instantiation and observations

`exists_entry` uses the existing preparation bridge with actual native
prepare/import/validity facts. It proves actual Core.Instantiate admission even
when R and D are both false: preparation/admission is not host response.
`instantiate_inv` characterizes **every** admitted entry, for arbitrary Core
host: unchanged allocated host store, resolved module frame, singleton call 0.
All empty initializer relations are inverted, and real allocation computes.

`transported_return` starts with actual native HostStart.Instantiation, then uses
both existing adapters and the discharged contracts to construct actual Core
Instantiate followed by actual Steps and result code, retaining the erased
reached-store relation. `transported_divergence` uses both genuine divergent
instantiation bridges, not a fuel or finite-success argument.

The actual start call resolves to a function-address/callRefType pair. Public
Core.callRef_host_inv exhaustively gives either an admitted return or an actual
host-divergence self-step. The frame is unchanged; there is **no void defined
caller frame** to block nonempty raw results. A returned result is terminal;
finite paths may delay arbitrarily via divergent self-steps when D holds.

For every actual admitted Core entry c, the public observation set is exactly

```lean
{ b | (∃ q, R q ∧ b = q.toCore.toBehaviour) ∨ (b = Behaviour.diverges ∧ D) }
```

The theorem classifies every finite and infinite observation without a target
execution premise or excluded label. Infinite-path inversion proves divergence
iff D; the converse is a genuine constant self-step trace, prefixed by the start
call. Native finite-result reflection and native InstantiationDiverges reflection
are both iff the corresponding actual Core behavior. Runtime numeric values map
to Core numeric values, result lists to lists, and then to Behaviour.returns;
Runtime.Result.trap maps to Core.Result.trap and Behaviour.traps. No Unit value
or runner stop marker substitutes for a Wasm result.

## Distinctions and negative controls

Tests prove an actual bridge-produced trap observation and a mixed observation
set containing trap, empty returns, returns of i32 7 and divergence. A direct
imported void start with a raw non-void reply **really returns that list** at
both native and Core boundaries; it is not silently treated as trap or as the
#9979 defined caller's blocked-arity frame. Core reference returns/exceptions are
excluded by the exact numeric-result-image policy, not presumed absent for
arbitrary target hosts.

When both R and D are false, actual admission still holds, the parked call has
no Step, and the public observation set is empty. This is blocked no-response,
not trap or divergence. The initial administrative call itself still steps.

A separate destructive Lime1 host that returns the empty store from the
allocated one-host store is proved **incompatible with every Core host** under
the existing HostCompatible contract: StoreExt would have to preserve address
zero in an empty function list. Earlier native destructive-store examples stay
valid natively; no claim that they transport is made.

## Limits and checks

This is a real non-noHost W2 slice, not arbitrary-host equivalence. Same-store
replies, carrier Unit, one imported void start and explicit pointwise policy
adequacy are substantive restrictions. Mutation/store extension policies,
arbitrary Core-only outcomes, general linking, broader modules and unrestricted
W2 remain open. No raw cross-language state equality, equal step counts or
host execution totality is claimed. No shared adapter/runtime/host/semantics,
default exports, dependencies, regions or roots changed; /work/repo untouched.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.HostTransport.Tests Silmaril.Wasm.V1.SOS.Success.Tests Silmaril.Wasm.V1.SOS.Instantiated.Tests Silmaril.Wasm.V1.SOS.Termination.Tests Silmaril.Wasm.V1.SOS.Reflection.Tests Silmaril.Wasm.V1.SOS.Transport.Tests Silmaril.Wasm.V1.SOS.CallerStart.Tests Silmaril.Wasm.V1.SOS.HostStart.Tests Silmaril.Wasm.V1.SOS.TrapStart.Tests Silmaril.Wasm.V1.SOS.FamilyInversion.Tests Silmaril.Wasm.V1.SOS.NopFamily.Tests Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.HostTransport.Tests +Silmaril.Wasm.V1.SOS.Success.Tests +Silmaril.Wasm.V1.SOS.Instantiated.Tests +Silmaril.Wasm.V1.SOS.Termination.Tests +Silmaril.Wasm.V1.SOS.Reflection.Tests +Silmaril.Wasm.V1.SOS.Transport.Tests +Silmaril.Wasm.V1.SOS.CallerStart.Tests +Silmaril.Wasm.V1.SOS.HostStart.Tests +Silmaril.Wasm.V1.SOS.TrapStart.Tests +Silmaril.Wasm.V1.SOS.FamilyInversion.Tests +Silmaril.Wasm.V1.SOS.NopFamily.Tests +Silmaril.Wasm.V1.SOS.NoStart.Tests'
```

Eighteen public API transitive axiom audits are restricted to propext,
Classical.choice and Quot.sound. Eleven unchanged predecessor test roots retain
success/trap/loop, native destructive-store, import rejection, fuel and blocking
controls. Checks are focused, not a full local suite.
