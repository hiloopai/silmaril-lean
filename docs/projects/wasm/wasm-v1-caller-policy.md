# W2: reusable defined-caller reply and post-store theorem

Opt-in API: `Silmaril.Wasm.V1.SOS.CallerPolicy.Thms`.
Generalizes [CallerTransport](wasm-v1-caller-transport.md) and
[exact add-global classification](wasm-v1-mutation-classification.md) toward a
reusable policy theorem, not another chosen global value.

## Fixed real caller, arbitrary exact reply relation

The program/entry remains the actual #9979 defined void caller: imported host0,
allocated void start1, body `[call 0]`, carrier Unit, Profile.spec, original
one-host input and positional import. The host receives the **allocated
two-function store**. Actual Core Instantiate entry admission/inversion,
validation/preparation and bridge bounds remain genuine predecessor theorems.
This is a reusable theorem for that caller schema, not arbitrary bodies/import
addresses/host carriers or initial stores.

`Replies := NativeResult → Core.Store Unit → Prop` permits arbitrary correlated
result/post-store pairs, including several stores for the **same** result.
`Adequate host R D` is explicit exact pointwise adequacy at the actual reached
host call: on empty arguments, returned Core outcomes are exactly
`∃ q, R q t ∧ result = q.toCore`, and divergence iff independent proposition D.
The target host is otherwise arbitrary. No response, nondeterminism, raw
non-void results, different post-stores, and return/divergence coexistence remain
expressible. Core-only results/throws are excluded by this **explicit** native
result-image adequacy contract, not by forward compatibility.

For every actual admitted entry c, arbitrary final state d and result res,
`instantiated_finishes_iff` proves:

```lean
Entry.Finishes .spec host c d res ↔
  ∃ t r, R r t ∧ CallerStart.VoidResult r ∧
    d = config (.done t r) ∧ res = r.toCore
```

Thus the exact local final store is the selected reply store t, not a fixed
unchanged/global9 store. If two permitted replies have different stores, actual
finite paths can have different final states, even with the same result. No
uniqueness beyond this relation is asserted. `projected_finishes_iff` gives an
exact iff at ANY chosen Core store projection, without assuming projection
injectivity or final-state uniqueness.

`instantiated_divergence_iff` proves divergence iff D; `instantiated_behaviours`
classifies the public set as the supported reply-image observations plus D
actual divergence. A rank proof over **every** actual Step excludes arbitrary
infinite traces when D is absent. A genuine host self-step after the actual
prefix constructs D divergence independently of source behavior/finite success.

## Minimal local invariants and arity blocking

The seven-phase invariant keeps the concrete pre-reply allocated store until
host return. Post-reply LABEL/FRAME/done phases carry the **chosen arbitrary
Core store t and native result r**. Reached post-reply phases entail R r t;
completed phase also entails VoidResult r. Actual call/context/host/exit rules
are inverted using public caller headers, never another topic's Proofs/Raw.

No post-store WF, frontier, allocated function, global typing or extension
condition is required for this **Core-local cleanup theorem**. No later call or
memory/global access occurs. The Core host rule itself preserves the frame;
LABEL/FRAME cleanup preserves that frame and the selected store. `post_reply_step`
and `post_reply_no_divergence` prove this for any host, arbitrary t/r. Even a
destructive empty store can locally propagate trap through this caller; this
is NOT a claim that such a reply transports through the adapters.

`raw_trace` reaches the actual returned frame for every permitted reply.
`frame_blocked_iff` says it is terminal iff the raw reply is not VoidResult
(trap or empty values). `no_frame_blocks_iff` is the exact necessary/sufficient
reply-typing contract, with no store-invariance hypothesis. `host_blocked_iff`
separates absent replies/no D. `terminal_cases` exhausts every actual reachable
terminal state: absent reply parked host, unsupported arity frame, or completed
result. Fuel is not used as divergence evidence.

## Adapter layer: explicit obligations, projected stores and reflection

`NativeAdequate src N D` states exact native replies at the actual allocated
native store and native divergence iff the same D. The transport theorems take
both **existing** contracts explicitly:

* Runtime.HostSemantics.Compatible V1.Func.toLime src lime;
* Lime1.Execution.HostCompatible lime host, including its StoreWF preservation
  and function StoreExt obligation at all relevant well-formed stores, and an
  outcome match at every erased-related Core store.

No new weakened adapter or blanket preservation axiom is introduced.
`allowed_post_preserves` derives StoreWF and StoreExt for EVERY permitted native
post-store from these contracts, exact native adequacy and the proved WF of the
actual allocated store. This applies even to raw arity-blocking replies; no
termination premise is used. Existing StoreWF checks saved function addresses
and memory bounds; StoreExt preserves allocated function types/frontier. These
are not a full global/reference/heap typing or arbitrary store-extension theorem.

`transported_return` constructs native Instantiation, then uses both genuine
instantiation adapters to produce actual Core Instantiate/Steps/result and
`StoreRel n d.store`, where exactly:

```lean
StoreRel n c := ToCore.Store.erase c = (n.mapCode V1.Func.toLime).toCore
```

For reverse store classification, `ReplySound R N` separately requires each
permitted Core reply store/result to have some permitted native reply store
with this relation. This is **pointwise reverse adequacy**, not a consequence of
asymmetric forward compatibility. `projected_finish` applies it to EVERY actual
finite target finish, yielding a permitted native post-store, supported result,
exact existing erased-store projection and the unchanged caller frame.

`native_result_iff` reflects arbitrary finite Core results to existence of a
genuine native Instantiation at a permitted after-store; the reverse direction
uses the actual adapters. `native_divergence_iff` reflects divergence using the
explicit shared D adequacy. Canonical entry statements apply to any admitted c
by the public actual Instantiate inversion. Neither reflection assumes target
execution/termination nor recovers a unique native post-store from a projection.
`transported_divergence` separately exercises both genuine divergent adapters.

## Installed instances and a two-store reply witness

Public adequate/native-adequate/sound instances cover:

* arbitrary installed unchanged-store result predicate Q and D (#10056);
* installed add-global A/D policy (#10068/#10069);
* a nondeterministic union permitting BOTH unchanged-store trap and add-global
  trap replies, optionally also D divergence.

The new mixed policy preserves WF/frontier by the already proved concrete
contracts, and discharges both adapters by combining their actual outcome
matches. Tests transport **both** permitted source post-stores through both
adapters, derive the actual global-addition WF/frontier from the generic
obligation theorem, and exhibit two actual finite Core paths with unequal stores.
The two returned HostOutcome replies differ in post-store; their result is trap
in both cases. No selected-response runner is introduced.

## Precise contract boundary and scope

The local theorem is deliberately stronger than the adapter theorem in allowed
stores. Destructive empty-store replies are locally executable after this host
call but incompatible with **every** target host under the existing adapter
preservation contract at the actual allocated two-function store (regression
proof retained). It would be false to generalize transport to all local R without
compatibility/WF/frontier obligations. It would also be false to infer reflection
or raw post-store equality from forward compatibility alone.

Store.erase discards segment fields and normalizes global declared types. The
relation can identify different raw Core stores; generic R may permit them.
Consequently the invariant carries actual t and `ReplySound` gives a projection,
not erasure injectivity or raw cross-language equality. The previous single-store
policies remain specialized cases, not a global uniqueness assumption.

No shared runtime/adapter/host/semantics/default/root/region/dependency edits were
needed; only new opt-in modules/docs. `/work/repo` untouched. Arbitrary source
bodies, non-Unit carriers, general initial stores, Core-only host results and
unrestricted W2 remain open.

## Checks

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.CallerPolicy.Tests
```

Focused --wfail and make check roots: CallerPolicy plus fifteen predecessors
(MutationClassification, HostMutation, CallerTransport, HostTransport, Success,
Instantiated, Termination, Reflection, Transport, CallerStart, HostStart,
TrapStart, FamilyInversion, NopFamily, NoStart), each `.Tests`, `+`-prefixed in
CHECK_TARGETS. Forty public API transitive axiom audits allow only propext,
Classical.choice and Quot.sound. Controls include unchanged/add-global instances,
actual two-store finite runs and both adapter witnesses, generic reflection,
explicit divergent adapter run, absence/admission/block, raw arity block,
arbitrary post-store cleanup, and destructive adapter incompatibility. Prior
success/trap/loop/fuel controls remain. Focused local checks, not full local
repository make check. Exact-head applicable CI gates and independent installed
replay with affected artifacts removed are required; dependency reuse reported.
