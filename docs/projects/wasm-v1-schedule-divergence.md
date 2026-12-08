# Two-import schedules: exact Core divergence and complete may-observations

Public API: `Silmaril.Wasm.V1.SOS.ScheduleDivergence.Thms`.
Tests/audits: `Silmaril.Wasm.V1.SOS.ScheduleDivergence.Tests`.

This closes the global Core divergence/public-observation boundary left by the
[two-import finite slice](wasm-v1-call-schedule.md), for exactly the same family.
Native SOS execution, adapters/transport/native reflection remain separate future
work. No change to the earlier one-import theorems or their scope.

## Actual family and separate contracts

Every `schedule : List Bool`: false is import0/env.left/tokenfalse; true is
import1/env.right/tokentrue. Both are void→void. Defined start2 follows that
arbitrary schedule. The original store has both imported hosts. Real native
validation/preparation, bounds, Core allocation and every-entry admission are
reused unchanged from CallSchedule. The actual entry is call2, connected to
invoke2/body by real startup Steps and inversions. Profile.spec, Bool carrier,
original input store/import addresses0/1 and numeric-list/trap returned image.

Returned `Adequate` and **independent** `DivergenceAdequate` are exact only at
successful histories with a call pending. D has type `Bool → Store Bool → Prop`,
not a store-only flag. `Lookup` still concerns only the actual next unresolved
callee, with the existing weaker NONFINAL `LookupAfter` criterion. No new
simultaneous-host preservation, global StoreWF/frontier or adapter assumption.

```
ReachedD R D schedule :=
  ∃ b remaining p s,
    History R schedule (b :: remaining) p s ∧ D b s
```

History is the installed compositional Segment of successful replies, with
ordered numeric prefix and actual post-stores. A final empty remaining schedule,
a post-trap state, or a different token at the same store is NOT a reached D site.

## Independent actual infinite-trace proof

`descent` handles EVERY actual Step from an admitted control. Its major rank
encodes remaining schedule length and phase:

| control | major |
| --- | --- |
| body remaining | `2 * remaining.length + 2` |
| parked b remaining | `2 * remaining.length + 3` |
| trapped | 2 |
| frame | 1 |
| done | 0 |

In the parked row, `remaining.length` counts ONLY the tail after its pending
head b; that current call has not yet returned. The trapped minor is
`w.length + tail.length + 1`, zero elsewhere. Thus body
(b::remaining)→parked b remaining→body remaining decreases major at each phase.
An arbitrarily large returned prefix may increase the later trap residue, but
the host trap reply lowers major. At equal trapped major, partial prefix OR
pending-tail cleanup strictly lowers minor. No uniform bound on reply size or
instruction count, and no fuel bound, is assumed. Actual host-D self-steps are
precisely the exception producing ReachedD at the actual head/store.

`no_divergence` unfolds the real InfiniteTrace and uses nested strong induction
on major/minor to contradict its next step if ReachedD is absent. It does not
use finite-success exclusion, finite result uniqueness or the finite classifier.
Strict trap-residue inversion is factored internally in CallSchedule; prior weak
inversion statements remain specializations, with only trapped_descent and the
unchanged empty-body inversion additionally exported.

For the other direction, `reached_site` constructs the genuine admitted-entry
prefix, `site_divergence` constructs a real constant infinite trace from the
actual pending host-D self-step, and InfiniteTrace.of_steps composes them.

`divergence_iff` and `instantiated_divergence_iff` consequently give exact GLOBAL
Core divergence iff ReachedD, including every genuinely admitted entry. This is
not merely local nonterminality or lack of finite results.

## Existing complete Core may-observations

Combine that independent infinite result with the installed exhaustive finite
classifier. Pointwise iff and set equalities (`observations`,
`instantiated_observations`) characterize the EXISTING Core `behavioursOf` for
EVERY actually admitted entry c:

```
{b | ((∃ t, Outcome R schedule t .trap) ∧ b = traps) ∨
     ((∃ t, Outcome R schedule t (.values [])) ∧ b = returns []) ∨
     (ReachedD R D schedule ∧ b = diverges)}
```

These are existential/may observations; success and divergence may coexist.
Raw nonempty results may block FRAME0, and absent host outcomes may block a
pending host; neither is a fabricated trap or divergence. Foreign Core results
are excluded only by the explicit numeric/trap-image returned adequacy. No
bespoke observer or unobserved raw-store equality is substituted.

## Inhabited changing-store and negative controls

`updatingDHost reply D` independently offers the selected returned result/post
store OR D at the actual token/received store. Host0 appends mutable i32 9,
host1 appends mutable i32 17. Returned adequacy and D adequacy are discharged
separately for EVERY reply/D/schedule; next lookup reuses CallSchedule's proof.

- Mixed [0,1,0], word replies: actual first reply[7] adds9, then pending host1
  receives that store/empty args with[7] retained below invocation. Host1/count1 D
  produces actual global divergence. The ordinary return alternative yields
  [7,101,9] FRAME blocking. Exact public set `{diverges}`.
- Wrong-token D: at the SAME actually reached count1 store, host0's relation really
  offers D while pending host1's does not. Successful-schedule suffix/count facts
  exclude every eligible D site, hence GLOBAL no divergence. With word returns,
  exact public set is empty, justified separately by finite exclusion and rank.
- Mixed empty replies plus host1/count1 D: actual finite success at globals[9,17,9]
  AND actual divergence; exact set `{returns [], diverges}`.
- Final-only D: a completed empty-success mixed history is inhabited and its
  exact three-global final store really offers D, but no call remains. GLOBAL
  no divergence; exact set `{returns []}`. Not a vacuous empty-history policy.
- Post-trap-only D: actual host1 sees count1 and traps, clears[7], skips the last0,
  finishes at globals[9,17]. That actual store really offers D, even for host0
  whose function still exists, but it is not reached by any successful history
  with a following pending call. All successful histories have at most one
  update. GLOBAL no divergence; exact set `{traps}`.
- Actual reached mixed trap residual has BOTH prefix[7] and pending tail[call0].
  Separate real partial-prefix and partial-tail Steps lower residue at equal
  major. Negative proof covers these, not just an atomic cleanup.
- Empty schedule, D everywhere: exactly `{returns []}`, no eligible D site.

## Checks and retained limits

```
lake build --wfail Silmaril.Wasm.V1.SOS.ScheduleDivergence.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.ScheduleDivergence.Tests'
```

Focused predecessor/audit commands are retained with release evidence. 50 new
public closure audits and all 54 prior CallSchedule closures plus two newly
exported wrappers are checked, together with the retained predecessor tests.
No sorry/new axiom/native_decide, runtime/host/semantics/adapter/default-root/
region/dependency-lock change. Only propext/Classical.choice/Quot.sound allowed.

Global divergence and complete Core observations are NOW proved on this fixed
scheduled domain, not still deferred. The [native finite scheduled successor](wasm-v1-native-schedule.md)
now provides real native execution/instantiation, both finite adapters and a
concrete discharge of their stronger contracts, plus conditional erased finite
reflection with same-chosen-endpoint/head/token ReplyLift. The subsequent
[scheduled native divergence/observation theorem](wasm-v1-schedule-native-divergence.md)
now adds actual native infinite traces, portable necessity through both infinite
adapters and this independent Core classifier, separate same-endpoint/head-token
DLift and existing native/Core public equality on that explicit portable domain.
Unconditional raw-state necessity and original-trace raw-prefix extraction for
this two-import family remain open. Arbitrary bodies/carriers/input stores/
profiles, aliased or reordered supplied import addresses, foreign Core replies
and unrestricted W2 remain open. Local next-callee lookup does not assert
adapter compatibility of identity replacement/deletion, nor does forward
compatibility supply any reverse outcome/D lifting.
