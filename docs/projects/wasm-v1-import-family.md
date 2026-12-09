# Representable finite void-import families: constructive SOS slice

Opt-in API: `Silmaril.Wasm.V1.SOS.ImportFamily.Thms`.
Regression/audit root: `Silmaril.Wasm.V1.SOS.ImportFamily.Tests`.

## Family and checked representation

For every natural `k` with **`k < 2^32`**, the token carrier is `Fin k`.
There are exactly `k` distinct supplied void host functions, in the original
contiguous order. Import `i` has name `env.<decimal i>`, token `i`, native address
`⟨i.val⟩`, and checked Wasm index `index hk i`. The sole defined void function
is allocated at address/index **`k`**, is the start function, and follows an
arbitrary `List (Fin k)` schedule. A schedule can repeat any token.

`index_roundtrip`, `start_roundtrip`, index/address/host injectivity, exact
supplied/input/module lookups, and allocated length `k+1` are proved.
`allocated_count_bound` establishes `k+1 ≤ 2^32`: there is no wrapping cast or
unmentioned smaller cutoff. The actual validation/preparation judgments impose
no additional function-count premise for this family. Their other obligations
are discharged, not inferred from representability: void call typing, genuine
import matching, actual allocation, host-only input well-formedness, and the
applicable no-global/table/memory/segment initialization bounds.

`valid`, `imports`, `allocate_exact`, and `prepare_exact` use the installed
native judgments and `prepare?`. `allocation` is actual Core allocation.
`exists_entry` proves actual Core `Instantiate` for every host and schedule.
`instantiate_inv` proves that **every admitted Core configuration** is the
specified entry (ordinary `call k`, not an assumed invocation). This is
**admission inversion, not execution inversion**.

## One finite-history layer, two genuine executions

`Segment` and `Outcome` are parameterized by the store type and a reply
relation. They record successful finite reply histories and either an exhausted
schedule or a trap at its actual pending head. No constructor contains assumed
SOS execution, termination, fuel, or target runs. `segment_trans`,
`segment_suffix`, and `segment_remaining_le` are reusable for both stores.

* Native `native_continuation_values/trap` instantiate the installed generic
  native call/host/cleanup lemmas. `native_segment_continuation`,
  `native_initial_body`, `native_history_reached`, and `native_outcome_frame`
  construct actual native rules/`Steps`. `native_instantiation_of_outcome`
  additionally uses real validation, import matching, preparation, and the
  supported void result condition.
* Core `call_continuation_step`, `continuation_values`, `trap_to_frame`,
  `segment_continuation`, and `outcome_frame` use actual Core rules and the
  installed generic host-return lemma. `entry_prefix` constructs the actual
  leading call and Wasm invocation. `finishes_of_outcome` gives genuine finite
  finishes for supported void results.

These are **finite sufficiency**, not exhaustive finite classification. Returned
values append in order; every callee gets `[]`. A trap clears the accumulated
prefix and remaining calls; its cleanup requires no further function lookup.

`Lookup`/`NativeLookup` concern only the next unresolved scheduled head at its
actual reached store. Their `After` versions ask for identity only following a
successful **nonfinal** reply, for the next head. `final_deletion` constructs a
native success even when the final reply deletes every function. This is a
local SOS control, **not adapter compatibility**. Store well-formedness or a
function-type frontier does not establish precise function identity. The
stronger universal related-store and preservation obligations of the installed
adapters remain separate; this slice does not claim their generalization.

## Grounding and changing-store controls

* `Fin 0` schedules are necessarily empty. Actual native success and actual
  Core finish hold for **any** host with this empty carrier. The defined
  function is at index0 and the allocated store has one function.
* At `k=1`, the singleton0 **function body** equals the installed caller body;
  preparation and allocated length2 are checked.
* At `k=2`, mapping Bool through `boolToken` gives exactly the installed
  two-import **function body**; admission and allocated length3 are checked.
  These are not complete module/store equalities: import names differ, and
  `Fin 1`/`Fin 2` are not the old Unit/Bool host carriers.
* At `k=3`, `mixed = [0,2,1,0]`; the defined function is at3, not at the
  schedule length4. All three host tokens are proved distinct.

The code-polymorphic native callback appends a fresh mutable i32 global
`10 + token`; its Core counterpart appends its translated global. A word reply
is `100*token + current_global_count`. The store fold names these callback
post-stores; it is **not an evaluator**. Policy histories are constructed and
then independently realized through actual native and Core rules.

`native_count_instantiation`, `count_finish`, and `every_entry_count_finish`
prove empty-reply success for **all** representable cardinalities/schedules,
with exact ordered global appends. The k3 tests check `[10,12,11,10]`.
`native_mixed_token2_seen` reaches the actual second pending invoke with prefix
`[0]` and store `[10]`; `native_mixed_token2_reply` has actual token2 receive
`[]` there and return201. Both actual raw-frame traces accumulate
**`[0,201,102,3]`**, with four ordered updates. This is not claimed to be a void
return or an exhaustive absence result: the supported `VoidResult` condition
fails for that raw prefix.

`native_mixed_trap` and `mixed_trap_finish` instead trap at actual token1/count2,
clear prefix `[0,201]`, skip final token0, and finish with globals `[10,12,11]`.
Fresh append is not `global.set`, module-global mutation, or arbitrary overwrite.

## Deliberate remaining boundary

The installed generic local continuation lemmas and generic frame-result helper
were sufficient: **no predecessor proof/API, runtime, host, semantics, adapter,
ToCore, dependency, region, or default-root edits were needed**.

The existing exhaustive `Control`/`Admitted`, arbitrary-step exit inversions,
strict trap-residue descent, and global divergence rank interfaces remain
specialized to Bool stores. Their length-based rank idea is reusable, but an
actual cardinal-parametric exhaustive proof needs coordinated carrier/frame/
control factoring. This change does not copy a Bool rank or infer global
termination from successful traces.

The [all-cardinality Core finite successor](wasm-v1-import-family-finite.md)
now supplies exhaustive **Core** finite necessity and exact-store finite iff
from every admitted entry by inversion of arbitrary actual steps. It retains
this history/Outcome interface and constructive sufficiency.

The [Core global divergence successor](wasm-v1-import-family-divergence.md)
also supplies an independent actual-infinite-trace all-k divergence iff,
with precise positive pending-token/store eligibility and genuine prefix/suffix
construction, not an inference from this finite slice.

The [portable finite bridge](wasm-v1-import-family-transport.md) now uses both
finite adapters and that exact Core classifier, with a separate consistent
returned ReplyLift threaded through the same already-selected native endpoints.
It preserves arbitrary related erased-store predicates and reconstructs actual
native Instantiation, including inhabited changing-store k3 return/trap models.
It does not provide standalone native raw-state necessity or original-trace extraction.

The [native divergence/existing-observer successor](wasm-v1-import-family-native-divergence.md)
now constructs actual native pending prefixes/infinite traces, uses both existing
infinite adapters and the Core classifier, and proves scoped native D iff and
mapped equality of the existing native/Core observers for every admitted entry.
The converse requires consistent returned ReplyLift and SEPARATE DLift at the
SAME already-selected actual native endpoint/head token/store; precise lookups
and both forward contracts remain separate. Inhabited k3 controls include
success+D, wrong-token/same-store D, final/post-trap/no-response exclusions and
both-forward+ReplyLift/failed-DLift independence. Reconstructed eligible native
sites are existential, not original raw-trace extraction.

Still deferred: arbitrary native raw-state/finite necessity, original native
raw-trace extraction, raw cross-language equality and broader-domain agreement.
The installed two-import results remain unchanged; they do not automatically
supply these remaining generalized theorems. No arbitrary import alias/reordering,
opaque token-carrier generalization, other Wasm bodies/profiles/original stores,
raw cross-language store equality, or unrestricted W2 result is asserted.

## Reproduce

Use the repository's pinned Lean/dependencies:

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.ImportFamily.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.ImportFamily.Tests'
```

The audit module prints transitive axioms for all 86 public theorem wrappers and
`threeBound`; only `propext`, `Classical.choice`, and `Quot.sound` are permitted.
The focused release checks also retain the 26 installed predecessor test roots.
