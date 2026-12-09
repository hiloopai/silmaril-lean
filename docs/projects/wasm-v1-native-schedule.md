# Native scheduled starts and bounded finite reflection

Public API: `Silmaril.Wasm.V1.SOS.NativeSchedule.Thms`.
Tests/audits: `Silmaril.Wasm.V1.SOS.NativeSchedule.Tests`.

This continues the [two-import Core finite family](wasm-v1-call-schedule.md)
and its [independent Core divergence classification](wasm-v1-schedule-divergence.md).
It adds **actual native V1 finite execution**, both existing finite adapters,
and explicitly conditional finite erased-projection reflection. It does **not**
claim native divergence or native/Core public observation agreement.

## Fixed genuine family

Reuse `CallSchedule` validation/import matching/`prepare?`, actual allocation,
translation bounds and all-entry Core admission. Every `List Bool` is the
schedule: false calls imported void `env.left` at index/address0/tokenfalse;
true calls distinct imported void `env.right` at index/address1/tokentrue.
Defined start2 contains the mapped schedule; original input holds both hosts.
Neither the empty schedule nor singleton0 has the old one-host store/module
metadata, even when the body agrees with NopFamily0/CallerStart.

The scope is this Bool carrier, original two-host input and supplied addresses
`[0,1]`, start2, Profile.spec and native numeric-list/trap reply image.

## Actual native rules and minimal lookup

The separately factored `CallNative` opt-in API adds five generic continuations:
`generic_call_step`, `generic_host_return`, `generic_continuation_values`,
`generic_clear_trap`, `generic_continuation_trap`. They expose the actual frame,
callee index/address/token, explicit module-address and store-host lookups,
and the real returned host relation with empty arguments. They derive native
`Step.call`, `Step.invokeHost`, LABEL/FRAME context and trap cleanup rules.
Post-reply cleanup requires **no** function lookup. The previous five Unit
statements remain specializations, with their audits retained.

`NativeSchedule.Segment` records successful native host replies and ordered
prefix concatenation. `segment_trans`, `segment_suffix` and
`segment_continuation` compose arbitrary schedules, not copied phase tables.
`Lookup` requires only the actual next unresolved callee at a successful
history. `LookupAfter` requires only the next head after a successful
**nonfinal** reply; `lookup_of_after` proves sufficiency from the initial input.
No identity lookup is required after the final return or trap.

`initial_body` is the actual allocated native invoke2 step. `history_reached`
constructs real native finite prefixes. `outcome_frame` constructs the final
FRAME result; `instantiate_of_outcome` uses actual LABEL/FRAME cleanup and
real validation/import matching/preparation to build native `Instantiation`.
A nonempty raw values result is not fabricated into a void success.

## Two unchanged adapters, separate reverse adequacy

`allocated_wf` and `initial_core_related` prove the actual starting closure/WF,
module/frontier and bounds obligations. `transported_steps` uses BOTH existing
V1→Lime1→Core finite-step adapters and the actual admitted call2→invoke2 prefix.
Its endpoint is **related**, not asserted raw-equal to a chosen Core endpoint.
`transported_history` specializes it to real native histories.

`transported_finish` uses BOTH existing finite instantiation adapters, genuine
translation bounds and all-entry admission inversion. The forward contracts
remain unilateral. Lime1→Core's returned WF/type-frontier and universally
related-store matching requirements are stronger than local next-callee lookup;
WF and type-frontier preservation do not imply host identity preservation.

`ReplyLift` is separate: for every actual Core successful history at pending
`b :: remaining`, **every already-chosen related native history endpoint**
at that same head/prefix/store must extend with the permitted Core reply at
**token b**, to a related actual native returned store. It contains no execution,
termination or assumed target-run field. `history_lift` threads the endpoint
selected by the previous inductive step; `outcome_lift` extends that same endpoint
for a trap. Forward compatibility does not supply this reverse adequacy.

`projected_instantiation_iff` states, for arbitrary Core-store predicate P:

```
(∃ nt, native Instantiation ... nt prepared.module r ∧
       P ((nt.mapCode V1.Func.toLime).toCore))
  ↔ ∃ ct, Core Outcome R schedule ct r ∧ VoidResult r ∧ P (erase ct)
```

Assumptions name Core returned adequacy and next lookup, native next lookup,
consistent ReplyLift, and both existing adapter contracts independently.
`finite_iff` gives portable native result existence; necessity is not standalone
native raw-state/path inversion. `projected_finish` reconstructs a native result
and related erased post-store for **every** admitted Core finite finish using
Core adequacy/lookup and native lookup/ReplyLift. No raw-store equality or
injectivity of store erasure is used or asserted.

## Concrete store-sensitive controls

`runtimeHost reply` is code-polymorphic, accepts only empty arguments and appends
a fresh mutable i32 global:9 for hostfalse,17 for hosttrue. `reply b k` sees the
actual token and received global count. This is fresh append, not global.set,
arbitrary overwrite or module-global mutation. `coreHost/coreReplies` use the
same policy. For every reply function and schedule, proofs discharge both
adapter contracts, actual returned WF/type-frontier preservation, erasure/bump
square, native precise lookup, Core returned adequacy/lookup and ReplyLift.

* Empty schedule: actual preparation/admission and native empty success for any
  host. Singleton1 exercises index/address/token1; all schedules with empty replies
  actually instantiate successfully with globals `schedule.map global`.
* Mixed `[0,1,0]`: real native history/prefix reaches host1 with received globals
  `[9]`, retained prefix `[7]` and empty args. Host1 returns `[101]`/adds17; the
  last host0 sees count2/returns9. The exact native FRAME0 endpoint contains
  `[7,101,9]` and globals `[9,17,9]`. This raw-frame trace is **direct native
  execution**. Excluding **all finite native instantiations** for every nonempty
  word schedule uses the **portable forward bridge plus Core finite exclusion**,
  not a claimed standalone native all-state inversion or global termination proof.
* Host1/count1 trap actually clears7, skips the last0, and natively instantiates
  with trap and final globals `[9,17]`. Both-adapter transported finite trap and
  raw word trace controls are formal witnesses.
* `mixed_chosen_lifts` quantifies an arbitrary already-chosen native first endpoint;
  its second returned lift produces nt, and its third starts at **that nt**.
  A concrete first history separately witnesses inhabitation.
* `forward_not_reply_lift`: BOTH forward contracts and both precise lookup
  obligations hold, yet ReplyLift fails at an inhabited actual initial site.
  The target has a genuine extra empty return; the source offers none.

## Reproduce and limits

Use the repository-pinned Lake/toolchain/public dependencies:

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.NativeSchedule.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.NativeSchedule.Tests'
```

Tests audit all55 new API exports and retain55 CallNative exports (50 old+5
new generic), the scheduled Core finite/divergence roots and the earlier chain.
No sorry/new axiom/native_decide, runtime/host/semantics/adapter/default-root/
region/dependency-lock changes. Only propext/Classical.choice/Quot.sound allowed.

The [scheduled native divergence/observation successor](wasm-v1-schedule-native-divergence.md)
now proves actual native pending-head prefixes/infinite traces, portable native
D iff through both infinite adapters and the independently ranked Core classifier,
separate same-chosen-endpoint/head-token DLift and equality of existing native/Core
public observers for every admitted entry on this portable domain. It does not
infer infinite facts from the finite proofs here.

Unconditional native raw-state inversion, original-trace raw-prefix extraction,
other carriers/bodies/input stores/profiles, aliased/reordered supplied imports,
foreign Core reference/throw replies and unrestricted W2 remain open. Finite
success/exclusion or local residual states alone do not imply termination/no D;
returned and independent D lifting remain separate.
