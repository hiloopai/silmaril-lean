# Direct native finite necessity for the checked void-import family

Public API: `Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Thms`.
This is a direct native finite classifier extending the constructive native
slice in [ImportFamily](wasm-v1-import-family.md), independently of the portable
finite bridge and native/Core observer agreement. It does not change Python or
overall SOS acceptance status.

## Domain and contracts

The domain is exactly the installed checked family: `k < 2^32`, `Fin k` host
identities, exactly `k` distinct contiguous supplied void imports, canonical
input/specification/numeric values and trap, a single defined void start at
index **k**, and an arbitrary `List (Fin k)` call schedule. The start index is
not the schedule length. No import aliasing, reordering, general carrier,
arbitrary initial store, general body or arbitrary Wasm claim is made.

`Policy k` relates the native pending token, native pre-store, complete native
result, and native post-store. `History` records successful reply edges, not
assumed executions. `Adequate` is an iff between actual native returned replies
and policy replies ONLY at positive successful histories and their actual
unresolved token/store, with callee arguments `[]`. It imposes no D condition.
`history_native_iff` identifies these histories with native returned-host
histories; `policy_history_reached` and `pending_prefix` independently construct
actual native `Steps` from real preparation.

`Lookup` identifies the exact next host at that reached store. WF and preservation
of function types are not substitutes. `LookupAfter` requires this only at the
next head/store after a successful **nonfinal** reply; initial lookup follows
from genuine allocation. Neither final success nor trap cleanup consults a new
function identity. The final-deletion control deletes every function and still
finishes, and is classified at that exact destructive native post-store.

## Main statements

* `next`: every actual native `Step` from an admitted control has another admitted
  control. This includes an enabled host-D self-step, returned values, trap, and
  arbitrary partial cleanup. It is not an admission-only inversion.
* `reachable`: induction over arbitrary actual native `Steps` from the genuine
  prepared entry, not a selected constructive trace.
* `finishes_only`: every such execution ending in a supported result has a policy
  outcome, `VoidResult`, and equality of the **entire native endpoint** with
  `nativeDone t r`.
* `finishes_iff` / `result_store_iff`: exact native finite execution iff policy
  outcome and void-frame result support, preserving the native store and result.
* `instantiation_iff` / `instantiation_iff_of_after`: the genuine native
  `Instantiation` iff canonical module instance, policy outcome at the **same
  native final store**, and `VoidResult`. Real validation, import matching,
  `prepare?`, allocation and the actual native start execution are retained.
* `actual_instantiation_iff`: specialization to actual native returned replies,
  needing only the precise reached-head lookup contract.

The single cardinal-independent control covers prepared invocation, source call
bodies, pending invocations, trapped code with arbitrary retained prefix/tail,
outer result frame, and completed results. Returned values preserve prefixes
and append in order. Native label exit can pass a raw nonempty result which the
void outer frame subsequently blocks. A trap discards the prefix and pending
calls through actual rules; cleanup is **not** assumed atomic.

Necessity uses native `Step.frame_inv`, `Step.label_inv`, singleton defined-call
inversion, direct source-call inversion, native `CalloutAt.step_iff`, and native
pure-rule/first-redex inversions. No Core classifier, adapter, reverse lift,
erasure, cross-language raw equality, assumed run, evaluator, fuel or
termination field is used. Sufficiency uses the installed constructive native
history/frame execution and native result-frame rules. Historical public import
closures still contain their existing Core developments; they are not used as a
necessity proof or a transport argument here.

## Executed controls

For `k=3`, schedule `[0,2,1,0]` and fresh host-global append `10+i.val`:

* Actual raw word frame `[0,201,102,3]` at native globals `[10,12,11,10]`.
  `word_no_instantiation` is a separate universal supported-result exclusion from
  arbitrary native-step necessity and history length, not an inference from
  this stuck witness.
* Actual pending head 1 after returns 0 then 201, with prefix `[0,201]` at native
  globals `[10,12]`. Its actual trap reply produces globals `[10,12,11]`, retains
  the raw prefix and pending call 0 before cleanup, and ultimately traps without
  calling 0 again.
* Two different genuinely partial native cleanup paths: remove only 201 while
  retaining `[0]` **and** the pending call; or remove that call while retaining
  the entire `[0,201]`. Both are actually reached from preparation. The generic
  `trap_prefix_step` / `trap_tail_step` also retain arbitrary outer residues.
* Actual supported empty success at `[10,12,11,10]`, and actual supported trap at
  `[10,12,11]`; the exact native finite iff applies to every final endpoint.
* `withD` adds actual native D self-steps without changing returned replies.
  The actual noninitial raw pending site takes a D self-step and is classified
  by `reachable`. `withD_instantiation_iff` preserves identical finite native
  endpoints; it **does not** preserve global observations or imply no-D.
* No-response is genuinely reached and locally blocked, not treated as trap.
  `absent_instantiation_iff` classifies finite results including the empty
  schedule. Honest `k=0/1/2` tests use their own actual module/store/start metadata;
  the `k=2` test has schedule length 3 but start index 2.

These append controls are not `global.set`, module-global mutation or arbitrary
store overwrite. No host contract is inferred from the destructive deletion
control.

## Verification and boundaries

Focused warning-fatal target:

```sh
lake build --wfail +Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Tests
```

The retained native/W2 test roots and the three separately exposed existing
`CallerStart` inversion lemmas are replayed alongside it. Audit prints include
all public theorems in this topic. Allowed transitive axioms remain only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorry`, new axiom or
`native_decide` is permitted. Exact-head CI and installed-merge replay evidence
belong to the PR receipt; a focused build is not a from-scratch dependency or
runtime rebuild.

This completes standalone native **finite** necessity in this checked family.
It does not extract an original arbitrary native infinite trace or its raw
prefix/store, prove new global divergence/no-divergence classifications, broaden
bodies/carriers/import layouts, equate native and Core raw stores, or change
Python/overall acceptance. Existing scoped divergence and observer agreement
remain the separately installed results, not deferred work and not consequences
of finite exclusion.
