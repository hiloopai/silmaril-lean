# W2: compositional finite call sequences

This opt-in, deliberately bounded successor to
[#10083](https://github.com/hiloopai/silmaril-lean/pull/10083) handles the actual
void defined start whose body is `List.replicate n (call 0)`, for **every natural n**.
It proves native validation/preparation, actual Core admission and exhaustive
finite finish/stuck classification. **Global family divergence and native
execution/adapter reflection are deferred**, not silently supplied by finite
classification or successful examples. The successor
[CallDivergence](wasm-v1-call-divergence.md) now proves the all-n Core divergence
iff and complete public observation sets using an independent actual-step rank;
native execution/adapter reflection are not supplied by that Core proof. The
[CallNative](wasm-v1-call-native.md) successor now constructs actual native
histories/Instantiation and supplies conditional finite erased-projection
reflection through both adapters with explicit per-site reverse lifting;
the [NativeDivergence](wasm-v1-native-divergence.md) successor closes native
divergence/existing-public-observer agreement for that same portable family,
with separate same-endpoint D lifting, not raw store equality or arbitrary Wasm.

Public API:

- [`CallSequence/Defs.lean`](../../../Silmaril/Wasm/V1/SOS/CallSequence/Defs.lean)
- [`CallSequence/Thms.lean`](../../../Silmaril/Wasm/V1/SOS/CallSequence/Thms.lean)
- [`CallSequence/Tests.lean`](../../../Silmaril/Wasm/V1/SOS/CallSequence/Tests.lean)

The body varies, not the carrier/input/profile: import0 is the original void
`env.start` host, start1 is allocated as the sole defined function, `Unit`, the
original one-host input store, and `Profile.spec`. No binary-decoding theorem or
arbitrary-body/carrier/input/profile claim is made.

## Actual admission, not invented preparation

`valid`, `imports`, `prepare_exact`, `bounds` prove real native validation,
positional import matching, `prepare?` and the existing instantiation bounds for
all n. `calls_typed` is an induction using the genuine instruction typing rule.

`allocation`, `exists_entry`, `instantiate_inv` use the actual allocation,
initializer relations and existing preparation-to-Core theorem. **Every** actual
Core instantiation has `entry n`, whose code is `[call 1]`. Genuine forced steps
relate this admitted code to the mapped invocation and then the framed/labeled
body; these configurations are not asserted syntactically equal.

Native validation/preparation is not a native execution theorem. This first
promotion does not give a family of native Instantiation derivations or claim a
new family V1→Lime1→Core execution bridge.

## A reusable continuation, then composition

Four coordinator-approved exports in `SequentialRaw.Thms` restate its unchanged
arbitrary-prefix/arbitrary-tail actual call/host inversion and host-outcome
constructors. They are in their own commit; no prior proof body or statement was
changed. New code imports that public API, never the predecessor's proof modules.

`continuation_values` proves from actual Core rules:

```lean
s.funcs[0]? = some hostFunction →
host () s [] (.returned t (.values (coreValues q))) →
Steps .spec host
  (wrap s (vals (coreValues p) ++ call :: tail))
  (wrap t (vals (coreValues (p ++ q)) ++ tail))
```

This is a real call-resolution step followed by a real host-return step under
existing instruction/LABEL/FRAME contexts. **Any instruction continuation** may
be `tail`. Prefix p is not passed as callee arguments: actual invocation inversion
forces empty arguments from the preserved void host type. `continuation_trap`
reaches the real trap with the old prefix and pending continuation, then actual
trap cleanup discards both.

`Segment R a p s b q t` records a finite list of permitted **successful host
reply events**, with beginning/ending remaining calls, numeric prefixes and
stores explicit. Its constructor decreases remaining calls by one and appends
the returned numeric list. It is a Prop relation, not an executable evaluator or
a comparison runner. No execution is a field or assumption of Segment.

- `segment_trans` composes segments at their actual shared count/prefix/store.
- `segment_remaining_le` and `segment_mono` expose basic reusable structure.
- `segment_continuation` proves actual Core Steps for a segment extending a
  reached history, by induction using the arbitrary-tail continuation lemma.
- `History R n` specializes the beginning to n calls, empty prefix and the actual
  allocated store. `history_reached` is the corresponding actual reachability
  theorem, not a definition of expected execution.

There is one number-independent control invariant carrying the remaining count;
there is no fixed phase table copied for n=0,1,2,3 or for each subsequent call.
Trap residue deliberately overapproximates intermediate values/tails because
trap context rules can discard only part of a prefix/tail on one step. Actual
step inversion preserves its store and frame, and every such trap residue can
clean up. No exact language of intermediate trap residues is claimed.

## Exactly the reached host policy; separate next lookup

`R : Store Unit → NativeResult → Store Unit → Prop` may correlate each returned
numeric list/trap with arbitrary post-stores and has no uniqueness or totality
premise. Its second and later outcomes depend on the actual current store.

`Adequate host R n` requires the exact returned-outcome image only at stores in
positive-remaining histories. The policy is consistent with what the host can
observe (store and empty arguments), not an invented call-counter argument.
Histories can be realized as actual Core paths under these premises.
These are raw replies under the existing weak host interface: module validation
and void import matching do not themselves enforce returned void arity. No
well-typed-host progress claim is made for the deliberately non-void controls.

`Lookup R n` is a distinct exact host0 code lookup. `lookup_of_after` derives it
from the actual initial lookup plus `LookupAfter`: only a successful reply
**with another call remaining** must preserve the next host lookup. No lookup is
required after a trap or the final successful reply. StoreExt's function-type
frontier alone does not establish host identity; #10083's overwrite control is
retained among the predecessors.

The finite theorem does not exclude host divergence: a diverged outcome gives a
real local self-step, which finite-trace induction handles without mistaking it
for a completed call.

## Exhaustive finite and stuck classification

`Outcome R n t r` records either all n successful replies with final accumulated
values, or a trap reply at a reached positive-remaining history, discarding later
calls. Actual small-step inversion establishes necessity; segment continuation
and real cleanup establish sufficiency.

For **every actually admitted entry** c:

```lean
Entry.Finishes .spec host c d res ↔
  ∃ t r, Outcome R n t r ∧ CallerStart.VoidResult r ∧
    d = done t r ∧ res = r.toCore
```

`projected_finishes_iff` gives the exact iff for any chosen post-store projection.
The whole store, caller frame and result image are fixed by the full-state
statement; there is no assumption of a unique post-store or erasure injectivity.

`instantiated_terminal_cases` exactly characterizes all reachable configurations
with **no SOS step**:

1. A reached pending host site with no permitted returned reply **and no host
   divergence outcome there**.
2. The final void FRAME containing a nonempty accumulated numeric list.
3. A completed supported result configuration, trap or empty values.

`instantiated_blocked_iff` additionally excludes result code and gives exactly
cases 1 and 2. Neither a successful witness nor a finite result uniqueness
argument is used to exclude alternate finite paths. Numeric values do not cause
an early arity block while calls remain; the final FRAME 0 is the boundary.

**Terminal is local, not global termination.** A host-divergence self-step means
that site is not terminal, even with no returned replies. The theorem does not
classify infinite traces or prove global no-divergence. In particular, absence
of finite results is not presented as an empty public behaviour set, and the
success witness is not presented as an exact singleton public behaviour set.

## Grounding and actual store-threaded witnesses

Tests check:

- n=0's function is exactly installed `NopFamily.function 0`, and a real admitted
  zero-call defined start returns empty without consulting the host. Its module
  still has an unused import and different address metadata from the no-import
  NopFamily; raw module/store equality to that case is not claimed.
- n=1's function/module/entry equal CallerStart/CallerTransport; conditional exact
  finite characterizations agree with installed CallerPolicy on the same actual
  entry, with both policies explicit.
- n=2's function/module/store/entry equal SequentialStart/SequentialRaw; the new
  finite iff agrees with installed raw-first classification under both explicit
  adequacies, including its retained prefix behavior.

`updatingHost reply` computes its response from the **received store** and appends
one mutable i32 9 global. `updating_adequate` and `updating_lookup` discharge the
reached-point policy and separate lookup for any store-dependent numeric/trap
reply function.

For `emptyReply`, segment induction proves genuine actual finite execution for
**every n**, with n appended globals. Iteration in `count_globals` is only a
closed-form store projection, not a substitute semantics or runner.

For `wordReply`, the actual received globals length selects i32 `7 + length`
(modulo 32 bits). The real n=3 program reaches:

- second host with prefix `[7]`, one new global, empty callee arguments;
- third host with prefix `[7,8]`, two new globals, empty callee arguments;
- final FRAME with `[7,8,9]` and three new globals, where every Step is excluded.

`word_history_length` proves accumulated length + remaining calls = n;
`word_no_finish` excludes **every finite finish for every positive n**, not just
one selected blocked trace. No global no-divergence conclusion is inferred.

For `thirdTrapReply`, the third reached store has two new globals and selects
trap. `third_trap_finish k` executes the actual n=k+3 module: it clears `[7,8]`,
discards k further calls and finishes with three globals. Tests include n=4,
where a fourth call is genuinely discarded.

Further controls cover first absence, separately reached second absence,
explicit host-divergence self-step versus absence, arbitrary-tail value-order
composition, empty-second prefix retention, and arbitrary-store trap cleanup.
A destructive final empty reply legally finishes the one-call program locally;
the same policy fails the separate next lookup for two calls. **This local finish
does not establish adapter compatibility or frontier preservation.**

## Precisely deferred

- Global all-n divergence iff/no-divergence and complete public behaviour sets
  are not proved in this finite module; they are now discharged by
  [CallDivergence](wasm-v1-call-divergence.md).
- Native family execution/instantiation and both-adapter execution witnesses.
- Reverse native host-outcome/erased-store adequacy and native/Core reflection for
  this family. None is assumed or derived from asymmetric compatibility. A future
  reverse contract must supply actual host outcomes with consistent erased stores
  across the reached history, not postulate native runs or termination.
- Post-store WF/frontier obligations for family adapters. Local cleanup requires
  none; that does not weaken the existing contracts.
- Core-only reference/throw host replies outside the native numeric/trap image,
  arbitrary bodies/carriers/initial stores/profiles, and unrestricted W2.

No semantics, runtime, host contract, adapter, dependency, region or default root
is changed. Mutation is host-only fresh-global addition, not global.set, overwrite
or a module-defined/imported global operation.

## Reproduce

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.CallSequence.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.CallSequence.Tests +Silmaril.Wasm.V1.SOS.SequentialRaw.Tests'
```

The tests audit **52** public theorem closures (49 original exports plus the
subsequently factored strict trap-residue descent and two unchanged startup
successor exports); predecessor tests audit the
**four newly exposed unchanged continuation proofs**, as well as their 46 earlier
exports. Only propext/Classical.choice/Quot.sound are permitted. Promotion also
retains the eighteen predecessor test roots. No sorry, new axiom, native_decide,
private source/dependency or bundled paper is introduced.
