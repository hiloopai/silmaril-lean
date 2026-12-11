# W2: all-n Core divergence and complete public observations

This opt-in successor closes the **Core divergence/public-observation** deferral
of [CallSequence / #10089](wasm-v1-call-sequence.md). It reuses that actual
validated/prepared/admitted defined void start `replicate n (call 0)`, its
`Segment`/`History`, all-Step control invariant, finite result classifier and
separate lookup contract. No synthetic runner, fabricated preparation, assumed
execution or postulated termination is introduced.

**Native family execution, V1→Lime1→Core execution transport, reverse erased-store
host-outcome adequacy and native/Core reflection are not supplied by this
Core-only module.** Native
validation/preparation from #10089 is not mistaken for native execution.
The successor [CallNative](wasm-v1-call-native.md) now supplies actual compositional
native executions and a portable **finite** projection/reflection bridge through
both adapters, with independent consistent per-site reverse outcome lifting.
The [NativeDivergence](wasm-v1-native-divergence.md) successor now adds actual
native infinite traces and portable existing-public-observer agreement on this
same fixed family, with independent same-endpoint D lifting.

Public API:

- [`CallDivergence/Defs.lean`](../../../Silmaril/Wasm/V1/SOS/CallDivergence/Defs.lean)
- [`CallDivergence/Thms.lean`](../../../Silmaril/Wasm/V1/SOS/CallDivergence/Thms.lean)
- [`CallDivergence/Tests.lean`](../../../Silmaril/Wasm/V1/SOS/CallDivergence/Tests.lean)

## Exact reached-point policy

Retain the predecessor's `Adequate host R n` for returned numeric/trap-image
outcomes and **separate** `Lookup R n` for imported host0. It can still be derived
from `LookupAfter`, requiring identity preservation only after successful
nonfinal replies. StoreExt's type frontier does not imply host identity.

The additional independent divergence contract is precisely:

```lean
DivergenceAdequate host R D n :=
  ∀ k p s, History R n (k + 1) p s →
    (host () s [] .diverged ↔ D s)
```

No assumptions are made about D at other stores. Neither a globally true D nor D
at a final/aborted post-store counts by itself. `ReachedD` is

```lean
∃ k p s, History R n (k + 1) p s ∧ D s
```

The history has **at least one call left**. Its stores and numeric prefixes are
those threaded by permitted successful replies, not an invented counter input.
The exact policy is store-indexed, consistent with the host's actual received
store and empty arguments. It can permit returned replies and divergence
simultaneously. Observations below are the existing existential/may behaviours,
not a must-termination semantics.

## Actual-step well-founded exclusion

`descent` exhaustively handles the actual rules using public CallSequence
inversion, not just a chosen successful path. Every admitted control step either
strictly decreases a lexicographic natural pair or exhibits ReachedD.

| Control | Major stage | Minor residue |
|---|---:|---:|
| body with k calls remaining | `2*k+2` | 0 |
| parked host with k calls in its tail | `2*k+3` | 0 |
| trap with values w and pending tail | 2 | `w.length + tail.length + 1` |
| final FRAME | 1 | 0 |
| done | 0 | 0 |

**Counter convention matters:** body(k+1) resolves to parked(k), then a successful
host reply reaches body(k). Both lower the major rank. A trap response also
lowers that major stage even if its accumulated prefix is arbitrarily large.
There is no uniform bound on host-returned list length or on all instruction
steps. Partial trap cleanup lowers the sum of remaining values and instructions
at equal major stage; empty trap residue exits to FRAME, lowering the major.

The coordinator-approved predecessor factoring strengthens its existing
`split_head`/`trap_vals_inv` inversion, without duplicating it in another topic.
For every actual inner trap step:

```lean
u.length + rest.length < w.length + tail.length
```

The old weak inversion statements are unchanged and now follow from this
stronger result. LABEL exit alternatives are still inverted; no assumed atomic
clear or intended-path-only reasoning replaces actual contexts. Tests exhibit
both partial value-prefix deletion **and** partial pending-tail deletion.

`no_divergence` unfolds an actual infinite trace and uses nested strong induction
on this lexicographic pair. It never invokes finite finish uniqueness,
`word_no_finish`, a successful witness, or a fuel cutoff. The only possible
nondecreasing case is the real host-divergence self-step at a positive-remaining
history; its existence contradicts `¬ ReachedD`.

## Constructive divergence and every admitted entry

`reached_site` constructs actual Steps from the admitted `[call 1]` entry through
the successful Segment to the pending host call, retaining the accumulated
numeric prefix and current store. `site_divergence` uses the actual Core host
rule and enabled D outcome to build a genuine constant infinite trace at that
site. Prefixing this trace gives the positive direction.

Two additional approved thin predecessor exports expose its unchanged forced
startup successor inversions. They let infinite-trace unfolding relate actual
admitted entry to the body, rather than asserting mapped invocation and admitted
code are equal. Thus:

```lean
Diverges .spec host (entry n) ↔ ReachedD R D n
```

`instantiated_divergence_iff` applies to **every actually admitted entry**, using
the predecessor's genuine instantiation inversion. The proof is for all natural
n, Unit/original one-host input/Profile.spec, not only the concrete controls.

## Full Core public observation set

Combining this independent infinite-trace result with #10089's exhaustive finite
classifier gives `behaviour_iff`, `behaviour_cases`, `observations` and
`instantiated_behaviours`. In set form:

```lean
behavioursOf .spec host (entry n) = {b |
  ((∃ t, Outcome R n t .trap) ∧ b = .traps) ∨
  ((∃ t, Outcome R n t (.values [])) ∧ b = .returns []) ∨
  (ReachedD R D n ∧ b = .diverges)}
```

This is equality of the existing public Core behaviour set. It excludes Core
throws, nonempty return observations and foreign reference results under the
stated numeric/trap image contract. Raw nonempty accumulated values may instead
block at final FRAME0; absence without a D self-step blocks at its reached host
site. Neither blocking case is a public trap or divergence observation.

The finite full final-state/store-projection theorems are reused unchanged.
Their nondeterministic/correlated post-store support is retained. No raw
cross-language store equality, native reflection, or erasure injectivity is
assumed to obtain this Core-only set equality.

## Concrete instances and regressions

`updatingDHost reply D` extends the predecessor's real store-dependent callback:
it may return `reply s` and append a fresh mutable i32 9 global, or diverge when
D holds at the **received** store. `updatingD_adequate` and
`updatingD_divergence` discharge both reached-point contracts for arbitrary reply
and D functions; lookup preservation is the unchanged concrete function-store
proof from #10089.

- **n=0:** any host, even one with divergence enabled everywhere, has exactly
  `{returns []}`. There is no positive-remaining successful history.
- **n=1/2:** tests equate the new divergence formula and complete observation
  characterization with installed CallerPolicy/SequentialRaw, under both sets
  of explicit adequacy premises, on the exact same actual entries.
- **n=3 actual store-threaded divergence:** numeric replies read actual globals
  lengths 0/1 and return [7]/[8]. The third host receives two globals, prefix
  [7,8] below its invocation and empty arguments; D enabled at length 2 yields
  a real infinite trace. If it instead returns [9], final FRAME [7,8,9] blocks.
  The complete public set is therefore exactly `{diverges}`.
- **Supported success plus divergence:** with empty replies and D at length 2,
  n=3 has exactly `{returns [], diverges}`. A successful finite run does not
  establish no-divergence.
- **Nonvacuously unreachable enabled D:** the empty-reply n=3 history reaches its
  real final store with three globals; D is genuinely enabled there, and all
  successful histories are inhabited. No calls remain at that store. The rank
  theorem excludes divergence and the set is exactly `{returns []}`.
- **n=4 third-trap skip:** the third callback sees two globals and traps, clearing
  [7,8] and discarding the fourth call. D is enabled at the actual three-global
  post-trap store, but no successful history reaches a fourth host site there.
  `third_trap_history_bound` proves every successful history has at most two
  globals. Global divergence is excluded independently and the exact set is
  `{traps}`.
- **All-n predecessor witnesses strengthened:** the original pure empty-reply
  policy now has exactly `{returns []}` for every n. The pure numeric word
  policy has exactly the empty set for every positive n: its finite paths block,
  and independent rank descent excludes divergence. Previously only finite
  success/absence statements were claimed.

Store-only count/projection lemmas describe the actual threaded stores. They do
not replace execution: histories are connected to actual Core Steps, and the
positive infinite traces are explicitly constructed from legal rules.

## Scope and promotion discipline

Only three predecessor API exports were coordinated: factored strict
`trapped_descent`, and unchanged-proof `start_successor`/`invoke_successor`.
Factoring and startup wrappers have separate commits; all 49 prior audits are
replayed along with the three additions. No runtime, host, semantics, adapter,
region, dependency or default-root edits occur.

The body/carrier/input/profile remain fixed as above, and returned outcomes stay
in the native numeric/trap image. Raw replies under the existing weak host
interface need not respect declared void result arity; no typed-host progress
claim is made for non-void controls. Core-only reference/throw replies, arbitrary
bodies/carriers/input stores/profiles, native execution/Instantiation, both-adapter
family execution transport, reverse erased-store host-outcome adequacy and
native/Core family reflection are not supplied by this Core-only module. The
[CallNative](wasm-v1-call-native.md) successor supplies native execution and the
conditional finite bridge (not native divergence/full behavioural reflection).
Local cleanup has no post-store WF
requirement; that does not relax the existing adapter WF/frontier requirements.
Fresh host-global addition is not global.set or a module-global operation.
Unrestricted W2 is not completed.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.CallDivergence.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.CallDivergence.Tests +Silmaril.Wasm.V1.SOS.CallSequence.Tests'
```

Tests audit **27 new public theorem closures**, with only
propext/Classical.choice/Quot.sound, plus the three approved predecessor exports
and its 49 prior closures. Promotion retains nineteen predecessor test roots.
No sorry, new axiom, native_decide, private dependency or bundled paper is added.
