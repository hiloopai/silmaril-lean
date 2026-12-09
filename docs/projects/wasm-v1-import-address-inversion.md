# Remapped native local inversion and control step

API: `Silmaril.Wasm.V1.SOS.ImportAddressInversion.Thms` (24 exports).
Shared predecessor API: `ImportFamilyNativeFinite.generic_pending_step_iff`.

**This is the requested local-inversion fallback, NOT full finite necessity.**
It establishes exhaustive actual native call/pending steps and a local policy
control step for the same remapped [Layout](wasm-v1-import-addresses.md), plus
actual returned-history/trap progress and supported trap witnesses. It does NOT
classify arbitrary native Steps from preparation or give a whole-run endpoint
iff. No parallel global classifier is introduced.

## Why this factoring, not a duplicate classifier

#10134 already exposes genuinely generic native `call_inv`, `trap_inv`,
`pure_label_call` and result/pure-frame facts. Those public APIs are reused where
applicable. But its `Control k` ties logical schedule `Fin k`, store host carrier
`Fin k`, and canonical frame/configuration and initial history together. Layout
separates logical m, module n, preexisting extent l and its actual module frame.
Reusing the full control engine would require a larger reviewed redesign;
copying it would create a parallel classifier. That remains separate work.

An exact three-file predecessor factoring was reviewed and approved BEFORE any
predecessor edit, in a separate commit. It generalizes the SAME old
`CalloutAt.step_iff` / `Answer.iff` proof cases to independent:

* native carrier H and whole native store s;
* actual frame f and the fixed void frame/label wrapper;
* actual function address a and host token fn;
* arbitrary values prefix p and administrative tail.

`generic_pending_step_iff` says EVERY ACTUAL Step from that pending configuration
is exactly one of:

1. an actual returned value list q at native poststore t, with the WHOLE target
   configuration preserving f and appending q to p before the original tail;
2. an actual returned trap at t, with the WHOLE target configuration preserving
   f, **retaining p and tail** around the trap before cleanup;
3. actual host D and identity of the whole source/target configuration.

The existing `parked_step_iff` STATEMENT and hypotheses are unchanged; it now
specializes that generic proof. Only `Proofs/.../ImportFamilyNativeFinite/Local`,
`ImportFamilyNativeFinite/Thms`, and its `Audit` change. One new wrapper and one
audit, no old assumptions weakened. Existing `pending_callout`, `parked_next`
and remaining proofs stay unchanged. No predecessor definitions or docs change.
The generic helper is shared by both the existing classifier and this adapter.

## Actual remapped local necessity

`call_successor` uses #10134's public generic call inversion and pure/frame facts
to classify EVERY actual native Step at a remapped call prefix. Checked module
index resolution identifies its actual supplied address; the whole result is
the precise pending configuration, not an assumed chosen call step.

`pending_step_iff` specializes the shared generic pending inversion to Layout's
actual supplied address, actual token and actual frame. No raw cross-language
comparison, Core classifier, transport, adapter, reverse lift or erasure.

`Adequate` is explicit and ONLY concerns returned outcomes at positive
successful policy histories, with actual token/store and arguments `[]`.
`Lookup` is the precise reached pending **address AND token** at that actual
store, not merely WF or a function-type frontier. `pending_control` exhausts
EVERY actual pending Step under those contracts:

* returned values extend the successful policy history and append in order;
* a trap establishes a policy outcome and preserves exact native trap residue
  and native poststore;
* D is only an enabled same-configuration LOCAL self-step.

Returned adequacy does NOT imply D adequacy. No D adequacy is assumed here, and
no rank, InfiniteTrace, global D/noD or observer conclusion is drawn.

## Progress is separate from execution inversion

`history_native_iff` relates policy successful histories and actual returned
history graphs under returned adequacy. **That is not inversion of arbitrary
native execution.** `native_lookup`, `history_reached` and `pending_reached`
reuse #10139's genuine constructive native histories to build actual prefixes.
They do not assert that all executions follow a particular chosen trace.

`trap_reached` constructs the exact raw native trap residue from an actual
positive successful history and trap reply. `trap_instantiation` uses installed
actual native cleanup plus label/frame exit to build genuine native
Instantiation at that exact poststore. This is sufficiency, NOT necessity or an
iff. The chosen completion uses actual rules, not an atomic cleanup assumption
about all possible native steps. No final/trap cleanup function lookup.

## Nonidentity N4/L6 example and actual partial cleanup

The genuine #10139 preparation is retained unchanged: module import count4,
preexisting store extent6, logical selected count2, physical schedule `[3,0,3]`.
Start **INDEX4 resolves to fresh ADDRESS6**; preexisting address4 is still host0.
The first call really follows **slot3 → ADDRESS2 → TOKEN4**, three distinct
numbers, not an identity specialization.

The new callback model returns `[400,900]` at token4/count0, appending native
global14. The next actual reached pending head is module slot0/ADDRESS4/TOKEN0
at that exact first store. Its actual count1 reply traps and appends global10.

* `fixture_head_pending` / `fixture_head_return`: actual preparation-prefix and
  first actual returned step.
* `fixture_pending`: actual reached NONINITIAL pending site, prefix `[400,900]`,
  whole native first store with globals `[14]`.
* `fixture_trap_step_iff`: EVERY actual Step at THIS concrete site has exactly
  the whole native target `trapRaw`: prefix `[400,900]`, trap, pending source
  call3, whole second store with globals `[14,10]`. This local iff is NOT an
  endpoint iff from preparation.
* `partial_prefix_step` and `_reached`: remove ONLY900, retaining400 AND pending
  call3 around the trap, at the same exact native second store.
* `partial_tail_step` and `_reached`: remove ONLY pending call3, retaining BOTH
  values `[400,900]` around the trap at that same store.
* `fixture_instantiation`: actual supported trap result at the exact whole
  second native store. It is an inhabited constructive witness, not universal
  result exclusion or uniqueness of whole runs.

Both partial directions are actual native context steps following the same
actually reached raw trap, not hypothetical admissible states. Unrelated
preexisting addresses0 and3 remain the actual host2/host5 instances outside the
supplied image. Appended globals `10+actualToken.val` are fresh host-global
appends, not `global.set`, module-global mutation or arbitrary overwrite.

## Checks and remaining scope

```sh
lake build --wfail +Silmaril.Wasm.V1.SOS.ImportAddressInversion.Tests
```

New root plus ALL35 retained roots, including every changed predecessor.
All24 new-topic exports and the one shared helper are axiom-audited; only
`propext`, `Classical.choice`, `Quot.sound`, no `sorry`, new axiom or
`native_decide`. Exact-head gates, fresh per-PR one-attempt clearance and
independent actual-merge replay belong to the receipt. All directly changed
predecessors must be freshly rebuilt along with every new module; dependency
and unaffected caches may be reused, not a from-scratch runtime rebuild.

No other predecessor/shared API/docs, runtime/semantics/host/adapter/ToCore/
default-root/lock/region changes. Layout retains injective slot/address maps,
separate host-token permutation, checked contiguous void module, native Fin l
carrier and canonical preexisting fields. No address aliasing or general
body/input/carrier claim.

**Still separate:** a shared parameterized full control invariant and induction
covering arbitrary actual Steps from this remapped preparation; complete exact
supported return/trap necessity and finite endpoint iff. This PR does not deliver
those results. No exhaustive cleanup classifier, Core/rank/infinite/observer or
Python/overall acceptance extension.
