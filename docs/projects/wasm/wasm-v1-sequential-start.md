# Native V1 SOS: a store-threaded two-call defined start

This opt-in slice continues [the reusable one-call policy](wasm-v1-caller-policy.md).
It does not complete W1 or unrestricted W2. It adds a **different, real admitted
module**: one void import at index/address 0, and a void defined start at index 1
whose body is exactly `[call 0, call 0]`. The carrier remains `Unit`, the input is
`HostTransport.nativeStore`, and the Core profile is `Profile.spec`.

The implementation is in
[`SequentialStart/Defs.lean`](../../../Silmaril/Wasm/V1/SOS/SequentialStart/Defs.lean),
[`Thms.lean`](../../../Silmaril/Wasm/V1/SOS/SequentialStart/Thms.lean) and
[`Tests.lean`](../../../Silmaril/Wasm/V1/SOS/SequentialStart/Tests.lean).
It changes no runtime, host, adapter, validation, semantics, region or default export.

## Actual preparation, allocation and entries

`valid`, `imports`, `prepare_exact` and `bounds` prove real validation, positional
import matching, native `prepare?` and existing adapter instantiation bounds.
Allocation appends the **two-call** defined function to the one-host input store.
Both calls therefore execute against a two-function store initially, not against
the original one-function input.

`allocation`, `instantiate_inv` and `exists_entry` use the actual Core allocation,
initializers and `Instantiate`. Every admitted entry equals `config .start`, whose
code is `[call 1]`. Native execution starts at the real prepared invocation of
function 1. The mapped invocation and the instantiated Core call are not asserted
to be syntactically equal.

## Reusable two-site classification

`Adequate host F T G D₀ D₁` states exact **reached-point** target host outcomes:

- At the allocated initial store, an empty return to `s` is allowed exactly by
  `F s`; a trap return to `t` exactly by `T t`; divergence exactly by `D₀`.
- After an empty first return to `s`, responses at **that actual returned store**
  are `G s r t`, with raw native result image `r.toCore` and post-store `t`.
  Divergence there is exactly `D₁ s`.
- Every `F s` preserves the particular host0 lookup needed by the next call.

`F`, `T`, and `G` are arbitrary relations, not fixed expected executions. They
can permit correlated alternatives and distinct stores for the same result.
`G` and `D₁` depend on the first returned store. Second-site adequacy is only
required for `F s`, not for an unreachable hypothetical store.

The first-reply restriction is explicit: **empty success or trap only**. It is
not inferred from the caller's void type. Second replies remain raw and can have
unsupported nonempty arity.

The all-Step invariant uses these phases:

```
start -> invoke -> firstCall -> firstHost
firstHost -- empty/F --> secondCall s -> secondHost s -- returned/G --> label t r
firstHost -- trap/T --> earlyTrap t -- discard remaining call --> label t trap
label t r -> frame t r -- VoidResult r --> done t r
```

Host divergence is an actual
self-step only at its reached host phase. Non-divergent steps strictly decrease
the phase rank (9 through 0). Actual context and exit inversion handles the
first host's remaining-call continuation and trap discarding. No synthetic
runner or assumed target trace replaces `Step`.

Define the composed permitted final replies by

```lean
Returned F T G t r :=
  (T t ∧ r = .trap) ∨ ∃ s, F s ∧ G s r t
```

For **every admitted entry** `c`, every `d` and every Core result `res`,
`instantiated_finishes_iff` proves

```lean
Entry.Finishes .spec host c d res ↔
  ∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧
    d = config (.done t r) ∧ res = r.toCore
```

This determines the entire final Core configuration given `t,r`, not merely
existence of a selected result. `projected_finishes_iff` gives the corresponding
exact iff for **any chosen store projection**, without injectivity or uniqueness.
Values other than the empty list and all Core throws are excluded here.

Independently, infinite-trace unfolding and rank descent prove

```lean
Diverges .spec host c ↔ D₀ ∨ ∃ s, F s ∧ D₁ s
```

Thus second-site divergence is counted only when a successful first reply makes
that site reachable. Finite classification is not used to infer termination.
`instantiated_behaviours` combines these two exact characterizations into the
public `behavioursOf` set. No fuel cutoff occurs in these statements or proofs.

`first_blocked_iff` and `second_blocked_iff` separate absent replies from explicit
divergence. `raw_trace` actually reaches the residual frame for every permitted
second raw reply. Existing arbitrary-store LABEL/FRAME inversion and blocking
apply directly to these same final configurations: a nonempty second result
passes LABEL and blocks at FRAME 0. Local cleanup requires no post-store WF,
frontier or host responses and cannot diverge; see the reusable
`CallerPolicy.frame_blocked_iff` and post-reply no-divergence API.

## Native execution and both actual adapters

Native constructors `native_prefix`, `native_second_reached`, `native_two`,
`native_early_trap`, `native_first_divergence` and `native_second_divergence`
construct real `Steps`/`Instantiation`/`InstantiationDiverges`. They use genuine
host outcomes and the exact post-first native host0 lookup, not assumed runs.

`ReplySound` is a separate reverse-adequacy obligation over **host outcomes**:
first trap and empty-success alternatives have native responses with erased
store relations; each allowed second reply or reachable second divergence has
a consistent pair of native first/second responses and the needed post-first
host lookup. It assumes no native execution or termination theorem.
`native_second_correspondence` constructs the native prefix at a related store
for every `F s`, including when call2 will block without a response.

With this explicit reverse adequacy and both existing forward compatibility
contracts, `native_result_iff` and `native_divergence_iff` prove finite/divergent
reflection. The Core→native directions construct native derivations; the
native→Core directions use the existing native→Lime1→Core theorems, actual target
instantiation and entry inversion. The canonical-entry statements apply to every
admitted entry via `instantiate_inv`.

`projected_finish` sends **every actual admitted target finite finish** to a
native instantiation with the same result image and

```lean
Lime1.Execution.ToCore.Store.erase d.store =
  (nativeAfter.mapCode V1.Func.toLime).toCore
```

This is an erased store relation, not raw cross-language equality. Compatibility
is asymmetric; neither the pointwise reverse obligation nor store injectivity
is derived from it.

## A concrete store-dependent policy, fully discharged

`runtimeHost A B E q D₀ D₁` and `coreHost` inspect the received store's actual
`globals.isEmpty`, not a fabricated call counter:

- On the initial empty-globals store, enabled reply `A` adds fresh mutable i32 9
  and returns empty success (`E=false`) or early trap (`E=true`).
- On the now nonempty-globals store, enabled reply `B` returns raw `q` and the
  same store. Divergence availability likewise changes from `D₀` to `D₁`.

`adequate`, `reply_sound`, `lime_compatible` and `core_compatible` discharge all
of the above obligations for every flag, second result and related Core store.
`allocated_wf`, `changed_wf` and `changed_frontier` prove actual WF and existing
function-type frontier preservation. The required host lookup is proved from
unchanged function instances, not assumed from the frontier contract.

`native_changed_seen` and `core_changed_seen` reach call2 with the changed store.
`native_success` and `transported_success` give a genuine successful native
instantiation and its actual two-adapter Core instantiation, finite execution,
public `returns []`, exact erased post-store and mutable-global projection
`[(var, i32 9)]`. The store still has both functions. This adds a global to empty
globals; it is not `global.set`, overwrite or an imported/module-defined global.

`transported_second_divergence` carries an actual reachable native second-site
infinite trace through both adapters. Tests separately check success, second trap,
mixed success/divergence, first no-response admission/block/empty observation set,
second no-response blocking, early trap with unreachable `D₁=true`, and actual
native/Core raw-second frame blocking and empty observation set. The unreachable
controls even enable the host's divergence at the changed store while proving
that the entry cannot diverge.

## Material boundaries, not weakened contracts

**Host identity.** `StoreExt` preserves function types, not host code. The tests
construct an actual two-function post-store in which host0 is replaced by a Wasm
closure of the same void type, prove StoreWF and StoreExt, and prove the host0
lookup is false. Consequently those existing preservation conditions do not
justify treating the second call as the original imported host. `Adequate` and
`ReplySound` keep the precise lookup requirement explicit; the add-global policy
proves it. No shared semantics or adapter contract was changed.

**First raw arity.** A nonempty first raw return need not block before call2.
`raw_first_continues` is a genuine Core trace for this admitted two-call module:
raw `[i32 7]` remains below the second ref/callRefType code. This countercontrol
explains why the reusable theorem explicitly restricts first replies. Unsupported
**second** raw replies really do block at FRAME 0. The successor [raw-first sequential theorem](wasm-v1-sequential-raw.md) now handles
arbitrary numeric first prefixes with concatenated second values, partial trap
cleanup and exact classification/reflection. This older theorem retains its
explicit first-reply restriction rather than silently changing its statement.

**Destructive stores.** Empty returned stores permit local result-only cleanup,
but the existing adapter frontier forbids deleting the allocated functions.
The tests re-prove that obstruction at this actual two-call allocated WF store.

Arbitrary bodies, carriers, initial stores, Core-only host results, arbitrary
compatible-host reverse adequacy and unrestricted W2 remain open. These are
bounded sequential composition/reflection theorems, not a general completion.

## Reproduce

Use the repository's exact pinned toolchain and dependencies:

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.SequentialStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.SequentialStart.Tests'
```

The test header prints 49 public theorem axiom closures, restricted to
`propext`, `Classical.choice`, `Quot.sound`. Retain predecessor test roots from
CallerPolicy through NoStart when checking the promotion. No `sorry`, new axiom,
`native_decide`, private dependency, bundled paper or new runtime root is needed.
