# W2: compositional native n-call execution and portable finite reflection

Starting from installed [#10101 / Core divergence](wasm-v1-call-divergence.md),
this opt-in development constructs **actual V1 native n-call executions** and
closes a bounded **finite** adapter/projection bridge for the same
[CallSequence](wasm-v1-call-sequence.md) module family.

**Necessity is conditional on portability/adapter hypotheses and concerns finite
result existence plus erased-store projection. It is not unconditional native
inversion or equality of raw native/Core final stores.** Native divergence and
full native/Core behavioural reflection remain outside this finite promotion.
The successor [NativeDivergence](wasm-v1-native-divergence.md) now supplies actual
native infinite traces and existing-public-observer agreement on this same
scoped family, under separate same-endpoint D lifting and portability.

## Public API and fixed inputs

- [`CallNative/Defs.lean`](../../../Silmaril/Wasm/V1/SOS/CallNative/Defs.lean)
- [`CallNative/Thms.lean`](../../../Silmaril/Wasm/V1/SOS/CallNative/Thms.lean)
- [`CallNative/Tests.lean`](../../../Silmaril/Wasm/V1/SOS/CallNative/Tests.lean)

Reuse the actual `CallSequence.sourceModule n`, `prepared n`, all-n validity,
imports, `prepare_exact`, bounds and actual Core admission/inversion. There is
one imported void host0, defined void start1 with `replicate n call0`, original
one-host input, Unit carrier and existing Profile.spec adapters. Nothing changes
runtime semantics, host contracts, translations, dependencies, regions or roots.
No predecessor API or proof edits were needed.

## Actual native continuation, not assumed execution

`Segment host a p s b q t` records successful **native host outcomes** from an
initial remaining count/prefix/store to a final count/prefix/store. Like the Core
history it is a logical reply history, not a runner or an execution field.
`History host n` starts at `n, [], (prepared n).store`.

`Lookup` is separate from outcomes and from StoreWF/frontier: every reached
positive-remaining history must find the precise imported void host0. It follows
from `LookupAfter`, which demands preservation only after successful NONFINAL
replies. No identity lookup is required after the last reply or a trap.

The reusable primitives are derived directly from actual V1 rules:

1. `call_step`: resolve call0 under any numeric prefix and arbitrary pending tail.
2. `host_return`: actual `Step.invokeHost`, under the same prefix/tail; the callee
   receives `[]`, not the accumulated prefix. Its actual returned store is used.
3. `continuation_values`: compose those steps, concatenating `p ++ q` in order.
   An empty later reply leaves p intact.
4. `clear_trap`/`continuation_trap`: legal native `trapValues`/`trapTail`, followed
   by label cleanup, discard accumulated values and all pending calls.

`segment_trans` composes histories. `segment_continuation` derives actual V1
Steps for any segment, given precise intermediate lookup. `initial_body` uses
real `Step.invokeWasm` on the actual allocated defined start; no synthetic
preparation is introduced. `history_reached` prefixes each segment with that
step. The native start opens its initial block in this step, while admitted Core
entry `[call1]` takes actual resolution/invocation steps; these are not raw-equal
configurations.

`Outcome` records either exhausted successful history or a trap response at a
positive-remaining history. `outcome_frame` constructs its actual native path to
the final FRAME. `instantiate_of_outcome` uses `VoidResult` to exit that frame,
producing genuine V1 `Instantiation` with actual validity/imports/preparation.
It needs **no adapters, assumed execution or termination premise**.

Raw numeric responses still accumulate beneath later calls. LABEL passes their
concatenation, but FRAME0 blocks unless it is empty. Trap clears the prefix and
skips remaining calls. Local terminal continues to mean no local SOS step,
including no host-D self-step; a selected finite witness is not a global
termination proof.

## Explicit consistent reverse lifting

Use the existing relation, not raw store equality:

```lean
CallerPolicy.StoreRel ns cs :=
  ToCore.Store.erase cs = (ns.mapCode V1.Func.toLime).toCore
```

`ReplyLift src R n` is an independent reverse-outcome contract. For **every**
reached positive-remaining Core history and **every already chosen** related
native history endpoint, every allowed Core reply must extend that same native
endpoint by an actual native host outcome with the same numeric/trap result and
an erased-related post-store:

```lean
∀ k p cs, CallSequence.History R n (k+1) p cs →
∀ ns, History src n (k+1) p ns → StoreRel ns cs →
∀ r ct, R cs r ct →
  ∃ nt, src () ns [] (.returned nt r) ∧ StoreRel nt ct
```

There are no target execution, native run or termination fields. This does not
choose unrelated native witnesses independently at each call. `history_lift`
is induction over the compositional Core Segment: its recursive native endpoint
is passed to the next ReplyLift application and extended by `Segment.values`.
`outcome_lift` handles exhausted history or the reached trap in the same way.
`native_of_core_outcome` then constructs actual native Instantiation using the
native continuation proofs. Tests universally quantify an already chosen
native first endpoint and force the second and third store-changing replies to
extend it consecutively.

## Both unchanged adapters and exact portable finite classification

`transported_steps` applies `Transport.steps_core`: actual V1 Steps pass through
V1→Lime1 and Lime1→Core with their existing compatibility hypotheses, starting
from proved all-n allocation WF/module-WF/related invocation. It prefixes the
actual admitted Core entry→invocation steps. `transported_history` specializes
this to native successful histories. Endpoints are **CoreRelated**, not asserted
raw-equal to a selected canonical Core configuration.

`transported_finish` similarly applies both genuine Instantiation adapters to
an actual native Instantiation, preserving its erased final store.

For Core exact returned-image `Adequate`, independent Core/native `Lookup`,
explicit `ReplyLift`, existing runtime `HostSemantics.Compatible` and Lime1
`HostCompatible` (including existing StoreWF/StoreExt requirements),
`projected_instantiation_iff` proves, for arbitrary erased-store predicate P:

```lean
(∃ nt, NativeInstantiation nt r ∧ P ((nt.mapCode V1.Func.toLime).toCore)) ↔
∃ ct, CallSequence.Outcome R n ct r ∧ VoidResult r ∧ P (ToCore.Store.erase ct)
```

Forward: transport the **actual** native execution through both adapters and use
#10089's exhaustive Core finite classifier. Reverse: inductively lift a
consistent native history and construct its actual V1 execution. No converse is
inferred from forward compatibility.

`finite_iff` expresses finite result existence iff supported native logical
Outcome existence under those same portable hypotheses. `module_exact` rules
out any alternative actual prepared result module. `projected_finish` lifts
**every actual admitted Core finite finish**, universally in its endpoint, to
native Instantiation with related erased final store, exact result and Core
frame. The fixed-module classifier loses no actual module outcome.

The necessary direction here is NOT independent native all-Step inversion. A
reconstructed native endpoint need only be erased-related to the endpoint of a
previously supplied native execution; raw endpoint equality or uniqueness is
not asserted. Arbitrary P supplies exact observation/projection equivalence at
the stated erased-store boundary, without assuming erasure injective.

## Inhabited changing-store family; obligations discharged

`runtimeHost reply` is a genuine code-polymorphic relational callback for any
`reply : Nat → NativeResult`. It reads the received store's current global count,
returns `reply count`, and appends a fresh mutable i32 9 global. It is not a
runner. The corresponding Core host is the existing `updatingHost` with the same
received-store count policy.

For **every** such reply function, not just fixed n1/n2 fixtures:

- `runtime_compatible` discharges the V1→Lime1 host contract.
- `core_compatible` discharges the Lime1→Core contract at every erased-related
  store, with actual returned StoreWF preservation and reflexive function-type
  frontier. `bump_wf` is the existing weak StoreWF notion, not a claim of full
  global/reference typing.
- Function-store equality across actual native histories proves precise
  `runtime_lookup`, independently of WF/StoreExt type preservation.
- `related_length`/`related_bump`, numeric/trap result equality and the received
  store count discharge consistent reverse `runtime_reply_lift`.
- Core exact adequacy and lookup are the predecessor's public updating-policy
  proofs. `runtime_projected_iff` supplies the full portable finite projection
  theorem with **all these obligations discharged**, for arbitrary n/reply/P/r.

## Regressions

- n0 has actual native success for ANY host, without invoking it. n1/n2
  functions/modules/prepared stores and native wrappers agree definitionally
  with CallerStart/SequentialRaw. The n0 body agrees with NopFamily 0, though
  import metadata intentionally remains the call-family module's metadata.
- `count_segment` and `count_instantiation`: empty replies give genuine native
  success for **every n**, with n fresh global9 slots. Iteration describes only
  the closed-form store projection; execution is derived from actual rules.
- n3 numeric replies observe counts 0/1/2 at distinct received stores and return
  [7]/[8]/[9]. The actual native trace reaches terminal FRAME [7,8,9] with three
  globals. `word_no_instantiation` excludes **every** native finite Instantiation
  for every positive n and arbitrary result/module, using actual forward
  transport and exhaustive Core finite classification, not just the chosen
  blocking trace. No native no-divergence claim is inferred from this exclusion.
- The actual n3 raw trace is transported through BOTH adapters to an admitted
  CoreRelated endpoint; no canonical raw equality or reverse stuckness inference
  is invented.
- A formal countermodel satisfies BOTH forward compatibility contracts while
  ReplyLift fails at an inhabited actual initial host site: the source has no
  replies and the Core host does reply. Thus forward contracts cannot supply
  the required reverse outcome adequacy.
- For n=k+3, the real third native callback traps after seeing two globals,
  clears [7,8], skips k remaining calls, and instantiates with trap and three
  globals. n4 exercises an actually discarded pending call.
- Tests force a second/third lift to extend an already chosen related native
  endpoint, exercise arbitrary-tail ordering and empty-later retention, and
  specialize exact projected finite iff with the concrete adapters.
- A destructive final empty reply really finishes locally at n1. The same
  policy refutes next-host lookup at n2. This deliberately does NOT discharge
  adapter StoreWF/frontier or claim compatibility of deletion.

## Remaining scope

**Native divergence and full native/Core behavioural reflection are not proved
in this finite module.** They are now supplied on the stated portable domain by
[NativeDivergence](wasm-v1-native-divergence.md), retaining separate D lifting.
The Core #10101 theorem is unchanged. A reverse divergence bridge would need a
separate reached-point native D-outcome lifting contract at the same consistently
paired histories, plus genuine native host-D infinite traces, not ReplyLift for
returned outcomes alone. We do not infer global native termination from finite
success, finite-result exclusion, terminal residuals or fuel.

Unconditional native raw final-state necessity via independent native inversion
is also not claimed. Arbitrary bodies/carriers/input stores/profiles,
Core-only reference/throw replies outside the native image and unrestricted W2
remain open. Source-global addition is not global.set or a module-global
operation. Local cleanup has no post-store WF need; adapter WF/frontier
requirements remain unchanged.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.CallNative.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.CallNative.Tests +Silmaril.Wasm.V1.SOS.CallDivergence.Tests +Silmaril.Wasm.V1.SOS.CallSequence.Tests'
```

Tests audit **50** new public theorem closures, permitting only propext,
Classical.choice and Quot.sound. Promotion retains twenty predecessor test
roots, including #10083/#10089/#10101. No sorry, new axiom, native_decide,
private dependency, bundled paper or predecessor API change is introduced.
