# Scheduled native divergence and public observation agreement

Public API: `Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Thms`.
Tests/audits: `Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Tests`.

This closes the divergence/public-observation deferral of the
[native scheduled finite bridge](wasm-v1-native-schedule.md), using the
[independently ranked Core scheduled classifier](wasm-v1-schedule-divergence.md).
The compared observers are the **existing** native and Core `behavioursOf`,
not a new observer, evaluator or execution oracle.

## Domain and contracts

Exactly the original two-import family: every `List Bool` schedule, distinct
void imports env.left/index0/address0/tokenfalse and env.right/index1/address1/
tokentrue, defined start2 and its genuinely validated/prepared original input.
Keep original supplied addresses[0,1], Profile.spec and the native numeric-list/
trap reply image. This is not arbitrary Wasm, another carrier/body/store/profile,
or aliased/reordered supplied imports.

Reuse `NativeSchedule` successful native Segment/History/Outcome, actual finite
continuations, genuine validation/import matching/prepare?/Instantiation,
next-head-only Lookup, successful-nonfinal-only LookupAfter, consistent ReplyLift,
both finite adapters and erased finite projection reflection. No predecessor
Lean modules, semantics, runtime, adapter contracts or default roots change.

`ReachedNativeD src schedule` means an ACTUAL successful native history at
`b :: remaining`, actual prefix p/reached store s, and actual `src b s [] .diverged`.
The pending schedule must be positive. A different token at that same store,
a completed history or a post-trap store alone is not an eligible D site.

`DLift` is independent reverse adequacy: at each actual Core pending history,
**every same already-chosen related native history endpoint** at that same
head/prefix/store must offer D at token b whenever Core D b cs holds. It is not
inferred from returned ReplyLift, precise function lookup, either unilateral
forward contract, WF or type-frontier preservation. It contains no execution or
termination fields. Core returned adequacy and independent D adequacy are
separate assumptions.

## Direct native infinite execution

`pending_prefix` composes the native successful history with the actual native
call rule at the current head's index/address/token. `host_divergence_step`
constructs a REAL host-D SOS self-step under arbitrary numeric prefix/tail,
LABEL and FRAME, using actual function lookup and empty arguments.
`site_divergence` supplies a constant native `InfiniteTrace` of that genuine
step. `initial_divergence_of_reached` prefixes it with the actual reached Steps;
`native_of_reached` packages genuine validation/import matching/preparation into
native `InstantiationDiverges`.

This direct sufficiency needs only the actual native history/D and next lookup;
it does not assume a target run, adapters, reverse lifts or termination.
`instantiation_divergence_iff_initial` uses actual deterministic preparation.

## Portable necessity and consistent converse

`transported_divergence` takes an ACTUAL arbitrary native InstantiationDiverges
through BOTH existing infinite adapters (`instantiationDiverges_toLime`, then
Lime1 `InstantiationDiverges.toCore`), real family translation bounds and actual
all-entry Core admission inversion. The Core classifier's negative argument
unfolds actual infinite traces with lexicographic remaining-length/phase/arbitrary
trap-residue descent, including partial cleanup. It is not finite exclusion,
result uniqueness, local terminality or fuel reasoning.

`divergence_iff` characterizes native InstantiationDiverges by Core `ReachedD`.
Necessity uses both infinite adapters and that independent Core classifier.
The converse uses `history_lift` to thread the previously selected native
endpoint through successful replies, then **separate DLift at that endpoint**,
and the direct native infinite construction. `native_reached_iff` also gives an
existential actual native reached site.

Portable necessity RECONSTRUCTS an eligible existential native history/site
using the two reverse lifts; it does **not** extract the original arbitrary
native trace's raw prefix/store. No raw-store equality or erasure injectivity,
unconditional native raw-state inversion or native-only global rank is claimed.

## Existing public finite and infinite observers

`finite_run_iff` links the ACTUAL native public finite-run condition to genuine
native Instantiation. `Sealed.steps` on initial invoke2 preserves the outer
caller frame; simply ignoring that final frame would not justify this link.
Combine this with the installed finite bridge and the independently proved
infinite result:

* `native_behaviour_cases`: exactly permitted trap, permitted empty return,
  or positive actual-head/store Core ReachedD.
* `observation_iff`: pointwise native membership iff mapped membership in
  existing Core `behavioursOf`.
* `observations`: mapped-set equality of those existing public observers.
* `instantiated_observations`: the equality for EVERY ACTUAL admitted Core entry.

All fixed-domain portability, Core adequacy/next lookup, native next lookup,
ReplyLift and DLift assumptions remain explicit. Return and D may coexist.
Blocking/absence does not fabricate a trap or divergence. Native finite
reflection still concerns result existence/erased projection, not raw stores.

## Inhabited concrete controls

The code-polymorphic callback independently offers the existing returned
`reply b receivedGlobalCount`/fresh append9-or17 policy OR a token/count D policy.
For ALL reply/D functions and schedules, proofs discharge both adapters,
returned WF/function-type-frontier obligations (reusing the finite model),
native precise lookup, returned ReplyLift and **separate** D lifting at every
already-chosen related endpoint. Core returned and D adequacy are discharged
separately. Fresh mutable global append is not global.set/module-global mutation.

* Empty schedule with D everywhere has no eligible site/no native divergence;
  exact native observer is `{returns []}`. Singleton1/initial tokentrue and
  two-import[0,1] native infinite witnesses ground the indexed construction.
* Mixed[0,1,0] word replies: actual host1/count1 sees store[9], empty args,
  retained7 and remainingcall0. Real native pending prefix and host1-D infinite
  trace give exact native `{diverges}`; the alternative word-return path reaches
  FRAME[7,101,9], not void success.
* Wrong-token control reaches the SAME native count1 store with actual pending
  tokenTRUE. TokenFALSE D is genuinely enabled and its function still exists;
  `wrong_token_self_step` is an actual LOCAL self-step for that OTHER token's
  configuration at this store, NOT a reached self-step of the scheduled prefix.
  Pendingtrue D is false. Portable global no-divergence plus independent finite
  exclusion gives exact native empty public set, not a synthetic trap/D result.
* Mixed empty returns: actual native success at[9,17,9] AND actual host1/count1
  infinite execution; exact `{returns [], diverges}`.
* Final-only D: an inhabited completed successful native history and actual
  native success at[9,17,9], with D really enabled there. No pending call,
  no native divergence; exact `{returns []}`.
* Post-trap-only D: actual second-host trap clears7/skips final0 and finishes at
  [9,17]; tokenfalse function still exists and D is genuinely enabled there.
  No eligible successful history reaches it with a pending call; no native
  divergence, exact `{traps}`. Existing partial prefix/tail cleanup rank tests
  are retained with the Core predecessor.
* `chosen_reply_then_D` starts from an ARBITRARY already-chosen native first
  endpoint, extends with the actual second returned host1 reply101 to nt, then
  invokes DLift at precisely THAT nt, now pending host0 with prefix[7,101].
  The first native history is separately inhabited.
* `forward_reply_not_D_lift`: both unilateral contracts, finite ReplyLift and
  precise native lookup hold for a real return-only source, but DLift fails at
  ACTUALLY reached host1/count1 with prefix7. The Core target independently
  offers extra D. No reverse D inference from forward/returned adequacy.
* `absent_observations`: genuine prepared singleton1 with a no-response/no-D
  host has empty existing native public set. Preparation failure, no-return,
  unsupported raw arity and explicit divergence remain distinct.

## Reproduce and remaining boundary

Use the repository-pinned public dependencies/toolchain:

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Tests'
```

Tests audit all51 new exported theorem closures and retain the25 predecessor
roots, including NativeSchedule and the independently ranked Core schedule
classifier. Only propext/Classical.choice/Quot.sound are allowed; no sorry/new
axiom/native_decide. No runtime/host/semantics/adapter/default-root/region/lock edit.

Scheduled native D and existing native/Core public agreement are NOW proved
on this explicit portable domain. Unconditional raw native inversion,
original-trace raw-prefix extraction, raw cross-language store equality,
other bodies/carriers/input stores/profiles/import aliasing/reordering, foreign
Core reference/throw replies and unrestricted W2 remain open.
