# All-cardinality Core finite necessity for void-import schedules

API: `Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Thms`.
Tests/audits: `Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Tests`.

This closes the **Core finite necessity** deferral of the
[constructive import-family slice](wasm-v1-import-family.md), for the same
`k < 2^32`, `Fin k`, original contiguous distinct void imports, defined start k,
arbitrary schedule, canonical input and `Profile.spec` domain. It does not
extend native necessity, divergence, adapters, or arbitrary Wasm.

## Actual admission, arbitrary actual steps, exact finishes

The installed `ImportFamily.exists_entry` and `instantiate_inv` provide genuine
Core admission and its all-entry inversion. They are not execution inversion.
This successor supplies the latter:

* One `Control k`/`Admitted` decomposition includes the **actual leading call**,
  Wasm invocation, body, parked host invocation, arbitrary partial trapped
  prefix/tail, result frame and done phases. There is no cardinality table.
* `start_inv` and `invoke_inv` invert arbitrary actual startup steps.
  `body_call_inv` and `parked_step_iff` reuse the installed carrier-generic local
  inversion APIs. The parked case includes the actual host-D self-step, so the
  finite proof does not silently exclude such steps or assume termination.
* `next` preserves this invariant through **every actual Core Step**.
  `reachable` and `admitted_reachable` induct over arbitrary actual finite
  `Steps`, not a synthetic runner, a chosen successful trace, or fuel.
* `result_control` excludes all non-done phases from actual result code.
  `frame_step_iff` supplies the real supported void-exit condition.

Under exactly the installed reached-head `Adequate` and `Lookup` hypotheses,
`admitted_finishes_iff` states, for **every actually admitted** configuration c:

```text
Entry.Finishes .spec host c d res
  iff there exist actual Core store t and native-numeric/trap result r such that
    ImportFamily.Outcome R schedule (ImportFamily.store hk schedule) t r
    and CallerStart.VoidResult r
    and d = ImportFamily.done t r
    and res = r.toCore.
```

The result is not merely existential result existence or an erased-store
predicate. It preserves the **entire actual final Core store**, final frame and
result. `result_store_iff` separately characterizes finishes at any prescribed
actual Core store. This is not cross-language raw-store equality. Sufficiency
uses the installed constructive theorem; necessity follows the arbitrary-step
invariant. `Outcome` remains the installed store-parametric policy history,
with no assumed execution/termination fields.

Returned adequacy restricts target replies to the stated numeric/trap image and
correlates each reply with its actual post-store. Precise lookup is needed only
at the next unresolved scheduled call and store. The installed nonfinal
`LookupAfter` implication remains sufficient. Trap/final cleanup uses no new
callee lookup. No adapter/WF/type-frontier assumptions are substituted for
identity, and no new adapter compatibility is inferred from this local result.

## Strict cleanup and conservative factoring

A separately approved predecessor commit generalizes **only** the existing
strict raw trap-residue proof across host carriers. The original Bool
`trap_code_descent` statement is retained as a specialization, and all existing
consequences remain unchanged. `CallSchedule.Thms` opt-in exports/audits the
new `trap_code_descent_generic` plus the existing carrier-independent
`trap_exit` (56 to58 audited exports).

`trapped_descent` lifts these to arbitrary all-k framed trapped configurations:
every actual step strictly decreases `prefix.length + tail.length`, or exits
the label. It covers partial cleanup rather than assuming an atomic trap clear.
`partial_prefix_cleanup` and `partial_tail_cleanup` construct genuine local
examples. This is **local residue descent, not a global rank or divergence
proof**. No Bool rank or cardinality table was copied. Runtime, semantic,
host, adapter, ToCore, default-root, region and dependency files are unchanged.

## Nonvacuous controls and necessity, not inference from witnesses

The retained 27 roots include the original k0/1/2 body/metadata grounding,
real preparation/admission, native/Core k3 success/trap/raw-frame derivations,
and final-deletion local control. New regressions add:

* **k0:** actually admitted no-import/no-response-host program finishes with
  empty values. **k1/k2:** empty callback finishes are classified with their
  entire updated Core stores, without false old-carrier/module equalities.
* **All k:** `empty_outcome_iff` and `empty_finishes_iff` give the exact unique
  final configuration/store/result of the append-global empty-reply policy.
  These follow store-parametric history inversion, not store erasure.
* **All positive schedules:** `segment_length` and `word_history_length`
  prove prefix-length conservation; `word_outcome_values` excludes traps and
  gives the length of **every** possible policy outcome. `word_no_finish`
  combines this necessity with the arbitrary-step finite iff to exclude
  **every** supported finite finish for the nonempty-word callback. It does
  not infer impossibility from one exhibited blocked frame.
* **k3 [0,2,1,0]:** actual empty success now has exact-store necessity.
  The retained genuine raw FRAME[0,201,102,3] trace is paired with the universal
  no-finish theorem; `nonvoid_frame_terminal` separately proves local lack of
  any frame step. Local terminality is not global termination.
* **Real k3 third-token trap:** `mixed_trap_prefix` reaches the actual trap with
  prefix[0,201], remaining call0 and globals[10,12,11].
  `mixed_partial_trap_finish` takes an actual **partial prefix** cleanup first,
  then disposes the remaining prefix/tail and finishes with the same actual
  three-update store and trap. Final call0 is skipped; no new lookup occurs.
* **No response:** `absent_finishes_iff` characterizes every finite finish:
  only an empty schedule finishes, at the actual original store with [].
  For a positive singleton, genuine admission and actual reached parked
  invocation coexist with no local step and no finite finish. This is not a
  fabricated trap, divergence, or admission failure.

No unrestricted host, alias/reorder, other body/carrier/input/profile,
native raw necessity, adapter reflection or public-observer equality claim is
made. The [all-cardinality Core divergence successor](wasm-v1-import-family-divergence.md)
now supplies independent global divergence iff a positive successful history
reaches the actual pending token/store permitting D: actual infinite-trace
unfolding with a single cardinal-independent lexicographic rank, and separate
actual-prefix/host-D infinite-suffix construction. A finite invariant, local
terminality, successful trace, strict cleanup residue, or finite impossibility
alone was not used to infer it. The [portable finite bridge](wasm-v1-import-family-transport.md)
now combines this exact classifier with both finite adapters and separately
threaded same-selected-native-endpoint ReplyLift, preserving erased-store
predicates and reconstructing actual native Instantiation. It is not standalone
native raw-state necessity or original-trace extraction. Native D and generalized
native/Core public-observer equality remain separate.

## Reproduce

Use the pinned public dependencies/toolchain:

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Tests'
```

The new audit prints all35 public theorem closures. Focused release checks also
retain the 27 predecessor roots and the two newly audited generic helpers.
Installed replay must freshly rebuild all8 new modules and all3 directly
changed predecessor modules; dependency/unaffected caches may be reused only
with that reuse disclosed.
