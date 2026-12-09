# Two-import scheduled void starts: Core finite slice

Public API: `Silmaril.Wasm.V1.SOS.CallSchedule.Thms`.
Tests/audits: `Silmaril.Wasm.V1.SOS.CallSchedule.Tests`.

This advances beyond the repeated-call0 family without changing its theorems.
It is **genuine preparation/admission plus compositional Core finite
classification**, not yet native execution/adapter/divergence reflection for
scheduled starts. The [one-import native observation theorem](wasm-v1-native-divergence.md)
retains its original domain and hypotheses.

## Program, carrier and actual entry

For every `schedule : List Bool`, false denotes import0 `env.left`, true denotes
import1 `env.right`. Their host tokens really differ (`Bool`), and both have
void→void type. The defined start is function2 with body
`schedule.map (fun b => call (index b))`, no locals, no other module components.
The original store contains those two hosts at addresses0/1. Both imports are
actually supplied, even for the empty schedule. `mixed = [false,true,false]`
means `[0,1,0]`.

`valid`, `imports` and `prepare_exact` prove actual native validation, import
matching and the result of the real `prepare?` allocator. `prepared` is not an
assumed preparation. Actual translation bounds (including initial StoreWF),
Core allocation, `exists_entry` and `instantiate_inv` establish **every** actual
Core admitted entry. The entry starts with real `call2`, not the mapped native
invoke2. Exhaustive startup Steps/inversions bridge that call, invocation and
body under `Profile.spec`. No target execution is a premise.

The empty and singleton `[0]` source bodies ground to NopFamily0 and CallerStart.
Their *metadata do not equal* the old one-import programs: this family has two
imports, start2 and Bool host tokens. Tests assert only the actual body equality,
actual preparation/admission, actual empty/singleton finite success, and the
appropriate state for THIS family.

## Composition and exact finite boundary

`Segment R a p s b q t` tracks successful replies while consuming the actual
remaining schedule. Its edges are host-token-indexed permitted result/post-store
pairs. Composition, suffix order, actual arbitrary-tail continuation and
reachability are proved. No n-specific fixed phase table is substituted for
composition. Host calls receive `[]`; previously returned numeric values stay
below the pending call. Later q appends to p; empty q retains p. A trap clears
the entire prefix and pending tail by real SOS cleanup, including partially
removed prefixes/tails in the exhaustive invariant.

The reused SequentialRaw continuation API is now parameterized over carrier,
frame, callee index, resolved address and host token, with **actual module and
store lookup premises**. The old Unit helpers retain their statements as
specializations. The generic host invocation has void signature; the Core
helpers permit arbitrary Core value prefixes, while this scheduled family's
replies/history stay in the native numeric/trap image. CallerTransport's pure
void frame-result exit proof is separately generalized over carrier, retaining
the old Unit statement.

`Adequate` states exact returned outcomes only at reached positive histories.
It does not exclude host D. `Lookup` requires **only the actual next unresolved
callee** to resolve to its intended token. `LookupAfter` requires that lookup
only after a successful NONFINAL reply and only for the next schedule head.
It does not require preservation of the just-used host, every imported host,
the original defined function, or any lookup after final success/trap.
These are code/identity conditions, not inferred from StoreWF or type frontier.

For any such Core host/policy/lookup, `instantiated_finishes_iff` states for EVERY
actual admitted c:

```
Entry.Finishes .spec host c d res ↔
  ∃ t r, Outcome R schedule t r ∧ CallerStart.VoidResult r ∧
    d = done t r ∧ res = r.toCore
```

`Outcome` is either a full successful history (values concatenated in order) or
a trap at a successful history with a pending call (remaining calls skipped).
VoidResult permits trap or empty values, not nonempty values. `projected_finishes_iff`
allows any chosen projection of the ACTUAL final Core store, not just result
existence. Necessity is an all-actual-Step invariant plus result-form inversion;
sufficiency constructs actual continuations/cleanup. No target run, termination,
reverse host adequacy or adapter is postulated.

## Inhabited controls

The code-sensitive received-store callback appends mutable i32 9 at host0 and
mutable i32 17 at host1. Its exact returned adequacy and next lookup are proved
for every reply function and schedule. Empty replies actually finish for every
schedule with exactly `schedule.map global` in order.

- Mixed `[0,1,0]`: first host0 returns[7] and adds9. The actual next host1 receives
  that changed store AND empty arguments with[7] retained beneath its invocation.
  It reads the received count1 and returns[101], adding17. The final host0 sees
  count2 and returns[9], adding9. Real FRAME0[7,101,9] is terminal. A length invariant
  and exact finite classifier exclude EVERY finite finish for every nonempty
  schedule in this word policy, not just the selected blocked path.
- Mixed trap: host1 tests its token AND received count1, traps after seeing host0's
  update. Real execution clears[7], skips the last call0, and finishes trap at
  precisely the two-global store[9,17], not a reset/fabricated store.
- A separate genuine mixed empty-success trace temporarily replaces slot0 with
  host1 while slot1 is next, then restores slot0/removes slot1 before the final
  call0, then deletes all functions after the last reply. The actual three
  continuations and cleanup succeed. Explicit lookup equalities/non-equalities
  witness why simultaneous identity preservation is unnecessarily strong here.
  **This is local Core execution, NOT a StoreExt/adapter compatibility claim.**
- Empty schedule succeeds with arbitrary host; `[0]` and mixed empty success
  have actual admission witnesses. Absent replies without D are genuinely
  terminal host blocking. Host D gives an actual self-step and is NOT terminal.
  Nonempty final FRAME blocking is not trap, preparation failure or fuel exhaustion.

## Checks and remaining boundary

Focused command (plus retained predecessor roots in review evidence):

```
lake build --wfail Silmaril.Wasm.V1.SOS.CallSchedule.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.CallSchedule.Tests'
```

54 new public theorem closure audits; four generic continuation exports and one
generic frame-exit export audited separately with retained predecessor tests.
No sorry, new axiom, native_decide, runtime/semantics/adapter/lock/region/default
root change. Only propext/Classical.choice/Quot.sound are allowed.

The [scheduled Core divergence successor](wasm-v1-schedule-divergence.md) now
closes actual infinite-trace/descent divergence and complete Core public
may-observation sets for this same family, with separate actual-head/store D
adequacy and unchanged next-callee-only lookup. It does not infer global facts
from these finite/local terminal lemmas.

The [native scheduled finite successor](wasm-v1-native-schedule.md) now adds
actual native compositional executions/instantiation, store-sensitive mixed
return/trap witnesses, BOTH-adapter finite transport and conditional erased
finite reflection with separate same-already-chosen-endpoint/head/token
ReplyLift. The concrete callback family discharges both adapter contracts and
WF/frontier obligations separately from local lookup. Native raw-frame traces
are direct execution; their all-finite-instantiation exclusion is portable.

The [scheduled native divergence/observation successor](wasm-v1-schedule-native-divergence.md)
now proves native D iff with actual infinite execution/transport, separate
same-chosen-endpoint/head-token D lifting and existing native/Core public
observer equality on the explicit portable domain.

**Still open in THIS two-import family:** unconditional native raw-state
necessity and original-trace raw-prefix extraction. Finite success/exclusion and local terminal facts
alone do not assert global termination or absence of divergence. Arbitrary
carriers, aliasing/reordered supplied addresses, other original stores/bodies/
profiles and foreign Core reference/throw replies are not covered. Unrestricted
W2 remains open. The finite successor states its stronger adapter hypotheses
separately from the weaker next-callee-only lookup here.
