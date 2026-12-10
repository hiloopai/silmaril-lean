# Native V1 SOS: raw first replies in the real two-call start

This opt-in development continues [SequentialStart](wasm-v1-sequential-start.md),
installed by [#10076](https://github.com/hiloopai/silmaril-lean/pull/10076).
It reuses that **actual** validated/prepared/admitted void defined start,
`[call 0, call 0]`, with import0, start1, `Unit`, the original input and
`Profile.spec`. It removes that theorem's empty-or-trap restriction on first
numeric replies. No runtime, host contract, semantics, adapter, old API,
dependency, region or default export changes are needed.

Public definitions and statements:

- [`SequentialRaw/Defs.lean`](../../../Silmaril/Wasm/V1/SOS/SequentialRaw/Defs.lean)
- [`SequentialRaw/Thms.lean`](../../../Silmaril/Wasm/V1/SOS/SequentialRaw/Thms.lean)
- [`SequentialRaw/Tests.lean`](../../../Silmaril/Wasm/V1/SOS/SequentialRaw/Tests.lean)

## The actual boundary: an empty second reply does not erase the first

The native and Core rules agree on the following concrete controls:

| First reply | Second reply | Actual residual/outcome |
|---|---|---|
| `[i32 7]` | empty values | LABEL passes `[i32 7]`; FRAME 0 blocks |
| `[i32 7]` | `[i32 8]` | LABEL passes `[i32 7, i32 8]`, in that order; FRAME 0 blocks |
| `[i32 7]` | trap | pending values are discarded by trap propagation; entry traps |
| empty values | empty values | entry returns empty values |
| arbitrary numeric prefix | absent second response, no divergence | actual second host site blocks |
| arbitrary numeric prefix | second host divergence | actual infinite trace retains the prefix at that site |

`native_second_reached` and `second_prefix` reach the genuine second lookup with
the first numeric list **below** the second ref/invoke code. The second callee
receives `[]`, not this prefix: actual invocation inversion forces its argument
suffix to have length zero from the preserved void host type. The prefix is the
surrounding instruction context. It survives an empty second response.

`native_raw_two` and `raw_trace` construct actual native/Core paths through both
host replies to the residual frame. They do not presume that a raw first reply
blocks early or that a void declaration discards extra values. `values_frame_step_iff`
proves that the combined values frame steps exactly when **both** lists are empty.
Native `frame_terminal_iff` and Core blocking controls exclude every Step from
the nonempty concrete frames.

These are raw host replies under the existing weak host interface. Module
validation and import-type matching do not themselves require a Prop host's
returned list to match its declared void result type. No well-typed-host progress
claim is made for these deliberately non-void replies.

## Arbitrary correlated first prefixes and post-stores

Write `Values` for lists of the native runtime's numeric values (including its
integer and floating formats), and define

```lean
appendResult p .trap       = .trap
appendResult p (.values q) = .values (p ++ q)
```

The exact reached-point `Adequate host F T G D₀ D₁` permits:

- Any first numeric prefix/post-store pair `F p s`, or first trap/post-store `T t`.
- At each actual first returned store `s`, every second native-result-image/post-store
  pair `G s q t`, independently of surrounding values the host cannot inspect.
- First divergence `D₀`, and second divergence `D₁ s` only for an allowed `F p s`.
- The distinct precise post-first lookup `s.funcs[0]? = some hostFunction`.

This is not just a fixed-value family: `F` may correlate different numeric lists
with different stores, and `G` depends on that actual store. It also permits
multiple stores for the same result. When different prefixes share a store, the
second policy must be consistent there, as required by real host semantics.

The composed final-reply relation is

```lean
Returned F T G t r :=
  (T t ∧ r = .trap) ∨
  ∃ p s q, F p s ∧ G s q t ∧ r = appendResult p q
```

For **every actually admitted entry** `c`, every final `d` and every Core result
`res`, `instantiated_finishes_iff` proves

```lean
Entry.Finishes .spec host c d res ↔
  ∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧
    d = config (.done t r) ∧ res = r.toCore
```

Admission and entry equality are reused from the actual #10076 allocation and
initializer inversion. There is no fabricated preparation or comparison runner.
`projected_finishes_iff` gives the exact iff for **any chosen store projection**,
without assuming erasure injectivity or a unique post-store.

The exact supported combined-reply condition is

```lean
VoidResult (appendResult p q) ↔ q = .trap ∨ (p = [] ∧ q = .values [])
```

`all_replies_supported_iff` lifts this to every permitted composed reply. A
nonempty first prefix therefore requires a second **trap**, not merely a second
void values reply, to avoid a return-induced frame block. This condition is not
host totality and does not exclude absence or explicit divergence.

For the fully discharged concrete policy, `values_second_observations` proves
all observations exactly

```lean
{b | p = [] ∧ q = [] ∧ b = Behaviour.returns []}
```

when the two enabled replies return lists `p,q` without divergence. In particular,
nonempty combined lists give an empty public observation set, not a trap or an
infinite execution. `values_second_no_native` excludes **all** native finite
instantiations in that case, using the genuine forward adapters and the exhaustive
target classification, not merely a selected blocked native trace.
`trap_second_observations` gives exactly `{traps}` for any first prefix and a
second trap.

## Trap residue and independent termination

A second trap first leaves `vals prefix ++ [trap]` inside the caller's LABEL.
Actual context rules can discard only part of that prefix on a step. The tests
exhibit `[i32 7, i32 8, trap] -> [i32 7, trap]`. It would be wrong to insist that
every such step clears the entire prefix atomically.

The invariant therefore includes a trap-residue phase with a remaining Core value
list. `trap_inv` exhaustively classifies its steps: either the residue length
strictly decreases with the same store/frame, or empty residue exits LABEL to
FRAME trap. For termination the residue is safely overapproximated by arbitrary
Core values; no claim is made that the length-only invariant identifies every
intermediate list exactly.

A lexicographic `(stage, residue)` measure handles both effects: a host can
produce an **arbitrarily long finite** prefix, so no fixed natural rank bound
across all first replies is assumed. Entering a reply phase lowers the major
stage; partial trap cleanup lowers the minor residue length. All other
non-divergent steps lower the stage. Actual context and exit constructors are
inverted, not replaced with a synthetic evaluator.

Independent infinite-trace unfolding/rank descent proves, for every admitted entry,

```lean
Diverges .spec host c ↔ D₀ ∨ ∃ p s, F p s ∧ D₁ s
```

`instantiated_behaviours` combines this with the exact finite classification.
`trap_no_divergence` separately excludes divergence of arbitrary-store trap
cleanup for **any host**, even if that host has enabled divergence elsewhere.
Result-only LABEL/FRAME cleanup reuses CallerPolicy's corresponding facts.
No finite-success uniqueness argument or fuel cutoff stands in for this proof.

Tests include an inhabited raw-first `F` with `D₁` true only at an unreachable
second-site store and `D₀=false`: program divergence is still excluded. First
absence, second absence, early trap and unsupported combined arity are distinct
controls. With a nonempty first prefix and a second empty reply plus divergence,
the public set is `{diverges}`: the other alternative blocks rather than returns.
A second trap plus divergence instead has `{traps, diverges}`.

## Native execution, erased adequacy and genuine adapters

The native witnesses carry the same numeric prefix and reply-dependent store.
`ReplySound` explicitly gives consistent **host outcomes**, native host0 lookup
and erased post-store relations at both sites, including an allowed first reply
whose second site may subsequently block. It postulates no native execution,
expected target execution, termination or new axiom.

Together with target `Adequate` and both **unchanged existing** forward
compatibility contracts, this proves `native_result_iff` and
`native_divergence_iff`. Core→native builds real native derivations from those
outcomes; native→Core calls the existing native→Lime1→Core transport and actual
instantiation-entry inversion. Canonical-entry statements apply to every admitted
entry by the reused public inversion.

`projected_finish` relates **every** actual finite admitted target finish to a
native instantiation, with the same result image, exact caller frame and

```lean
Lime1.Execution.ToCore.Store.erase d.store =
  (nativeAfter.mapCode V1.Func.toLime).toCore
```

This is an erased relation, never raw cross-language store equality. Reverse
adequacy is not inferred from asymmetric forward compatibility.

The concrete `runtimeHost p A B E q D₀ D₁`/`coreHost` branch on received
`globals.isEmpty`. The first reply adds fresh mutable i32 9 and, unless `E` selects
early trap, returns raw `p`. The second site sees that changed store and returns
raw `q` or diverges according to separate flags. `adequate`, `reply_sound`,
`lime_compatible` and `core_compatible` discharge all obligations for arbitrary
prefixes, flags, second results and related target stores. Actual allocated/
changed WF and frontier are reused from #10076 because store updates and the
actual two-call module are unchanged; no typed-reply contract is smuggled in.

- `transported_trap` gives real native instantiation, both actual adapters, target
  instantiation/finish, public trap and mutable-global projection `[(var,i32 9)]`.
- `transported_second_divergence` transports a real native infinite trace that
  retains the first prefix at the reachable second host.
- `transported_countertrace` transports the **actual native raw frame trace**
  through both adapters from a proved initial simulation. Its actual admitted
  Core endpoint is related by the existing `CoreRelated` normalization relation;
  it is not asserted to be a chosen raw-equal Core configuration. Independently,
  `core_countertrace` constructs the concrete canonical residual frame using the
  real target rules, and the exhaustive classification excludes other finishes.

No native/Core result or divergence disagreement remains in this numeric-image,
fixed-module domain under these explicit premises. This is not unrestricted
reflection for arbitrary compatible hosts or a raw-state equality theorem.

## Retained material limits

Post-first host identity still needs the separate lookup premise. StoreWF and
StoreExt only preserve the existing function-type frontier, not code identity;
#10076's formal Wasm-overwrite countermodel remains a predecessor control. Pure
post-second cleanup needs no store WF locally, but genuine adapters retain their
preservation/frontier conditions and still forbid destructive deletion of the
allocated functions. Fresh-global addition is not global.set, global overwrite,
or a module-defined/imported global operation.

The program, carrier, original input and profile remain fixed. Core-only first or
second reference/throw results outside the native numeric image, arbitrary
bodies/carriers/initial stores and unrestricted W2 remain open.

## Compositional finite successor

[CallSequence](wasm-v1-call-sequence.md) handles the actual n-call body for every n
with arbitrary-tail continuation and composable remaining-count/prefix/store
segments. It proves exact finite and stuck classification, with actual n=3
store-threaded witnesses. Its global divergence and native execution/adapter
reflection are explicitly deferred; it does not supersede this two-call
reflection/no-divergence result. Four unchanged arbitrary-tail continuation
proofs are exposed here for that reuse.

## Reproduce

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.SequentialRaw.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.SequentialRaw.Tests'
```

The tests print **50 public theorem axiom closures** (including four subsequently
exposed unchanged arbitrary-tail continuation lemmas), restricted to
`propext`, `Classical.choice`, `Quot.sound`. Retain SequentialStart and its sixteen
predecessor test roots for the promotion. No sorry, new axiom, native_decide,
private dependency or bundled paper is introduced.
