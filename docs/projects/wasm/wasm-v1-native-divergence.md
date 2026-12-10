# W2: native n-call divergence and portable public observation agreement

This opt-in successor to [#10103 / CallNative](wasm-v1-call-native.md) closes its
native divergence/public-observation deferral **on the same fixed call family**.
It constructs real V1 infinite traces and compares the existing native and Core
public observers. No synthetic evaluator/observer, assumed run or termination
postulate is introduced.

**All necessity/reflection statements retain explicit portability, returned
reply lifting and separate D lifting. This is not unconditional native inversion,
raw-store equality, or agreement for arbitrary Wasm.**

## Domain and API

- [`NativeDivergence/Defs.lean`](../../../Silmaril/Wasm/V1/SOS/NativeDivergence/Defs.lean)
- [`NativeDivergence/Thms.lean`](../../../Silmaril/Wasm/V1/SOS/NativeDivergence/Thms.lean)
- [`NativeDivergence/Tests.lean`](../../../Silmaril/Wasm/V1/SOS/NativeDivergence/Tests.lean)

The actual module remains `CallSequence.sourceModule n`: imported void host0,
defined void start1 with `replicate n call0`, Unit carrier, original one-host
input and existing Profile.spec translation. Reuse actual validity/imports/
prepare_exact, native Segment/History, finite theorem, bounds, Core admission and
[Core divergence classifier](wasm-v1-call-divergence.md). No predecessor API or
proof changes were needed. Existing runtime/host/semantics/adapter/dependency/
region/default-root interfaces are unchanged.

## Direct native construction: a call must still be pending

```lean
ReachedNativeD src n :=
  ∃ k p s, CallNative.History src n (k+1) p s ∧ src () s [] .diverged
```

The successful native history contains actual native returned host outcomes,
not an execution assumption. Precise host0 `Lookup` is separate and can be
derived from NONFINAL-only preservation. It is not inferred from StoreWF or the
function-type frontier.

`pending_prefix` composes #10103's actual native successful-call segment and the
actual call0 resolution step. `host_divergence_step` uses real
`Step.invokeHostDiverges` under arbitrary value prefix and pending instruction
tail, LABEL and FRAME. The host receives **empty arguments**, not the accumulated
prefix, and its store/prefix/tail remain unchanged during its divergence step.
`site_divergence` constructs a genuine constant infinite trace of those steps.
Prefixing it gives initial native divergence and actual
`InstantiationDiverges` using genuine validation/imports/preparation.

**ReachedNativeD → native InstantiationDiverges is direct construction**: only
the actual history/outcome and separate native lookup are needed, not adapters,
Core policy, ReplyLift, D lifting or a termination premise.

D at a returned/final/post-trap store is not enough. There must be a valid
successful history reaching an actual pending call there. A returned prefix may
be nonempty: raw arity blocking at final FRAME0 does not prevent divergence at
an earlier still-pending host.

## Separate same-endpoint D lifting

Retain #10103's independent returned-outcome `ReplyLift`. Add only:

```lean
DLift src R D n :=
  ∀ k p cs, CallSequence.History R n (k+1) p cs →
  ∀ ns, CallNative.History src n (k+1) p ns → StoreRel ns cs →
  D cs → src () ns [] .diverged
```

Every already-chosen related native endpoint is quantified. This requires an
actual native **host outcome**, not an assumed native infinite execution.
`reached_lift` uses the existing inductive `history_lift`, then applies DLift to
that very same endpoint. There is no unrelated source-store reset at a later
site. A regression starts with an arbitrary chosen first native endpoint,
extends it with the second returned ReplyLift, and applies DLift at the resulting
second post-store for the third pending call, retaining [7,8].

A formal inhabited countermodel proves that **BOTH forward contracts plus finite
ReplyLift do not imply DLift**. The native/Lime callback returns empty values and
adds a global; Core offers those replies **and** D everywhere. Both unchanged
forward contracts and per-site returned lifting hold. DLift fails at the actual
initial positive-remaining history: the source does not offer a D outcome. This
is not an empty-policy/unreachable-site vacuity.

## Necessity uses actual existing infinite transport

Inspected the fixed-two-call native divergence construction and both existing
infinite/InstantiationDiverges adapters. They cover arbitrary actual native
infinite traces under their stated contracts, not just host-self-step traces
chosen by this proof.

`transported_divergence` applies the actual existing
`instantiationDiverges_toLime` and `InstantiationDiverges.toCore`, with existing
bounds, then actual all-entry inversion. Every native InstantiationDiverges
therefore diverges at the real admitted Core entry. The independent Core
all-Step rank/classifier gives Core `ReachedD`. No finite-result exclusion,
finite success, uniqueness, selected terminal trace or fuel bound substitutes
for this infinite reasoning.

`divergence_iff` proves:

```lean
NativeInstantiationDiverges ↔ CallDivergence.ReachedD R D n
```

Forward needs actual forward infinite transport and the Core exact
returned/D/lookup classifier; reverse uses returned-history lifting, separate
DLift, native lookup and the direct construction above. The combined
`native_reached_iff` additionally gives:

```lean
NativeInstantiationDiverges ↔ ReachedNativeD src n
```

Its **necessary** direction is portable: transport/classify, lift a consistent
native history and a D outcome. Its **sufficient** direction is the unconditional
actual native construction (with lookup). The necessary direction supplies an
existential valid native site, not an assertion that it extracted that precise
prefix/raw store from the originally supplied infinite trace. No independent
unconditional native inversion/descent theorem is claimed.

`instantiation_divergence_iff_initial` identifies the native predicate with
actual divergence of `NoStart.initial (prepared n)` using deterministic genuine
preparation, so the statement also concerns the actual initial configuration.
Tests exercise both configuration-indexed `Transport.divergence` (returning real
Lime1 and Core invocation divergence) and the all-admitted-entry Instantiation
bridge. Entry `[call1]` and mapped invocation remain related by actual steps,
not asserted raw-equal.

## Existing public observers, not a bespoke wrapper

The native observer is the existing
`V1.Execution.behavioursOf src (NoStart.initial (prepared n))`, with value type
`Runtime.Value`. Core is existing
`Core.behavioursOf .spec host (CallSequence.entry n)`.

The finite native observer accepts any finite endpoint whose code is a result,
whereas native Instantiation also records the result module/frame. To connect
them honestly, `finite_run_iff` uses public **Sealed.steps frame preservation**
for the actual initial invoke1. It proves actual observed finite runs correspond
to actual native Instantiation. This is independent of portability and does not
silently restrict the native observer's endpoint frame.

Combine that fact and #10103's portable finite projection theorem with the new
infinite theorem. `native_behaviour_cases` gives exactly permitted trap,
empty successful return and reached divergence observations under the scoped
policies. `observation_iff` and `observations` prove:

```lean
b ∈ V1.Execution.behavioursOf src nativeInitial ↔
  Behaviour.map Runtime.Value.toCore b ∈ Core.behavioursOf .spec host coreEntry

Behaviour.mapSet Runtime.Value.toCore
  (V1.Execution.behavioursOf src nativeInitial) =
    Core.behavioursOf .spec host coreEntry
```

`instantiated_observations` holds for **every actually admitted Core entry** via
real instantiation inversion. The hypotheses are exact reached Core returned
numeric/trap-image adequacy, exact reached Core D policy, separate Core/native
lookup, returned ReplyLift, separate DLift and BOTH unchanged adapter contracts
(including existing returned StoreWF/StoreExt requirements).

These are existing existential/may public observation sets: success and
divergence may coexist. Raw nonempty values can block at FRAME0 without a return
observation; host absence without D blocks without trap/divergence. Neither is
an admission/preparation failure or fuel exhaustion. No raw store equality,
erasure injectivity, arbitrary carrier/profile/body or general Wasm denotation
agreement is implied. Finite erased-state projection results remain those of
#10103, not a newly invented divergent-store observation.

## Inhabited changing-store model and controls

`runtimeHost reply D` extends #10103's received-global-count callback: it either
returns `reply currentCount` and appends fresh mutable i32 9, or offers D when
`D currentCount` holds. Core is the installed matching updatingDHost.

For **every** `reply : Nat → NativeResult`, `D : Nat → Prop` and n, proofs
discharge both adapter contracts, returned WF/function-type frontier, exact
function identity lookup, consistent returned lifting and separate same-endpoint
D lifting. Native successful histories erase/include the extra D alternative
without changing their returned outcomes; this does not assume a chosen run.
Core adequacy/D/lookup reuse public predecessor proofs.

`runtime_divergence_iff`, `runtime_observations`, `runtime_observation_iff` and
`runtime_behaviour_cases` have all these obligations discharged. D may be enabled
simultaneously with returned outcomes and need not hold only at reachable stores.

Regressions:

- n0 any reply/D function, including D everywhere: native observations exactly
  `{returns []}` and no native InstantiationDiverges. No call is pending.
- n1/n2 exact installed Core divergence formula agreement on the actual entries;
  existing #10103 n1/n2 module/preparation grounding retained.
- n3 actual changed-store native prefix: first two replies [7]/[8] add two
  globals; pending third host D produces a genuine native infinite trace.
  Word-return alternative leads to raw [7,8,9] block; exact public set is
  `{diverges}`, not a fabricated success or trap.
- n3 empty responses with D at count2: real native success with three globals
  **and** real native divergence, exact public set `{returns [], diverges}`.
- Nonvacuous final-store D: actual native success reaches the three-global final
  store, and its host relation genuinely offers D there. No call remains, so
  actual native infinite transport/Core rank exclude global native divergence;
  exact public set `{returns []}`. The no-divergence result holds for every n
  with D enabled only at count n, not just the sample.
- n4 post-trap D: actual third native reply traps after seeing two globals,
  clears [7,8], skips the fourth call and finishes at three globals. D is truly
  enabled at that actual post-trap store, but not at a successful-history host
  site. Native global divergence is excluded, exact set `{traps}`. The no-D
  argument holds for every n with this third-trap/count3 policy.
- Already-chosen second-reply/D-lift consistency and the inhabited forward+
  finite-lift/failed-D-lift independence control described above.

Fresh host-global addition is not global.set or a module-global operation.
Identity preservation is proved from actual unchanged function stores, not from
type-frontier preservation. Existing weak StoreWF is not full reference/global
typing. Native positivity needs no post-store WF, but portability keeps existing
adapter requirements unchanged.

## Verification and remaining boundary

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.NativeDivergence.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.NativeDivergence.Tests +Silmaril.Wasm.V1.SOS.CallNative.Tests +Silmaril.Wasm.V1.SOS.CallDivergence.Tests'
```

Tests audit **36 new public theorem closures**, only propext/Classical.choice/
Quot.sound. Promotion retains twenty-one predecessor test roots. No sorry,
new axiom, native_decide, private dependency or predecessor API edit.

The scoped native divergence and public-observation agreement are now proved
under explicit portability/adequacy, not still deferred on that domain.
Unconditional native raw-state/path inversion or native-only independent rank,
arbitrary bodies/carriers/input stores/profiles, foreign Core reference/throw
replies and unrestricted W2 remain open. Nothing here derives either reverse
lifting contract from asymmetric forward compatibility.

Beyond the repeated-call0 body, the [two-import scheduled-start successor](wasm-v1-call-schedule.md)
proves actual preparation/admission and compositional Core finite classification
for arbitrary schedules over distinct void imports0/1. It does not yet extend
this native divergence/observation agreement to those programs.
