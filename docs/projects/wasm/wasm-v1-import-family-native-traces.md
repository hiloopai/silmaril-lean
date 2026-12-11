# Direct native global divergence and original-trace extraction

Public API: `Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Thms`.
This extends the [direct native finite classifier](wasm-v1-import-family-native-finite.md)
with a cardinal-independent strict rank and **original native infinite-trace**
extraction. It does not use Core, adapters or reverse lifts to establish native
necessity. Python and overall acceptance status are unchanged.

## Domain, preparation and separate contracts

Exactly the installed checked contiguous void-import family: `k < 2^32`,
`Fin k` native host identities, k distinct contiguous supplied void imports,
canonical native input/numeric values/trap, sole defined void start **k**, and
an arbitrary `List (Fin k)` schedule. Start k is not schedule length. No aliasing,
reordering, general carrier/input store/body or arbitrary Wasm extension.

Returned `ImportFamilyNativeFinite.Adequate` and precise reached-head `Lookup`
remain explicit. The former is about returned replies only, at positive
successful policy histories with actual pending token/native store and `[]`
arguments. The latter identifies that precise next host, not just a function
with its type. `LookupAfter` from the finite topic supplies initial lookup plus
lookup only after successful **nonfinal** replies. Final/trap cleanup needs no
new host lookup.

`Eligible` names the **same actual native configuration**, successful history,
positive pending token, prefix and store, and an actual native host `.diverged`
outcome at that token/store. `DivergenceAdequate` is a separate optional iff
between actual native host D and a native policy at those same sites. It is not
part of returned adequacy and is not inferred from it, WF or a type frontier.
The independence control has actual noninitial execution and returned adequacy
and lookup but fails D adequacy there.

Canonical preparation is the installed genuine validation/import matching,
allocation and `prepare?`. `trace_prefix` follows the supplied original trace's
own edges from this entry. The instantiation iff canonicalizes genuine
preparation separately from the arbitrary-Step/infinite-trace reasoning.

## Native rank and every actual step

The existing native `Control`, `Admitted`, `next` and `reachable` invariant is
reused, not replaced by an evaluator or a table indexed by cardinality.
`rank_control` identifies a syntactic native configuration rank with:

| Control | Primary rank | Minor rank |
|---|---:|---:|
| prepared invocation | `2 * schedule.length + 3` | 0 |
| body | `2 * remaining.length + 2` | 0 |
| pending invoke | `2 * tail.length + 3` | 0 |
| trapped residue | 2 | `prefix.length + tail.length + 1` |
| outer result frame | 1 | 0 |
| done | 0 | 0 |

`trap_strict_inv` strengthens inversion **locally in this new topic**: every
actual native step at a trap strictly reduces prefix-plus-tail residue. This
covers arbitrary native context splits, including partial prefix and partial
tail cleanup. `trapped_strict_successor` retains the exact native store/frame
or exits to the actual trap result frame. No atomic cleanup assumption.

`descent` proves for **every actual native Step** from an admitted control:
strict lexicographic rank decrease, OR actual pending-host D eligibility **and
identity of the entire source and target configuration**. Success and trap
alternatives strictly decrease even when D is enabled. `reachable_descent`
uses the installed arbitrary-native-Steps invariant. Raw nonempty replies can
pass a label and block at the void frame; this is not divergence.

The code rank is certified only on these admitted checked-family shapes, not
on arbitrary native code. It is not a fuel counter or an assumed termination
field.

## What is extracted from EACH supplied original trace

All trace theorems quantify the given function `g : Nat → NativeConfig`, its
actual prepared entry, and **its own actual Step edges**. No alternate run is
selected to justify necessity.

* `original_first_self_step`: an actual index n, successful history, token,
  remaining schedule, prefix and native store with **`g n = parked ...`**, actual
  host D there, `g (n+1) = g n`, and a finite prefix following g's edges. Every
  earlier selected step **of g** strictly decreases rank.
* `original_constant_suffix`: an actual index n and exact native pending site
  **on g**, with `∀ m, g (n+m) = g n`. This preserves the whole native configuration,
  including its raw store and prefix, not an erased or existentially unrelated
  reconstruction.

The suffix statement is proved: `attained_min` first chooses the minimum
primary rank attained along g, then the minimum minor rank attained at that
primary value. At the resulting actual index, a future strict decrease would
contradict this attained minimum; every remaining actual step must therefore
be the same-configuration D alternative. Induction proves the constant suffix.

**The first D self-step need not start that suffix.** A nondeterministic host
can self-step and later return. The first-step theorem separately uses the
least selected self-step index; it does not assert constancy from that index.
No bound on the index or deterministic host behavior is assumed.

`divergence_iff` and genuine `instantiation_divergence_iff` classify existing
native `Diverges` / `InstantiationDiverges` directly by successful positive
history plus actual host D. Necessity comes from the original-trace theorem;
only sufficiency constructs a prefix and constant D witness. Optional
`policy_divergence_iff` consumes separate native D adequacy at the same site.
No global no-D claim follows from finite impossibility, absence, blocking or
terminality alone.

## Actual native controls

For k3 schedule `[0,2,1,0]`, the explicit `sampleTrace` has every edge proved by
actual native rules (`sample_steps`):

* first selected self-step at index4, token2, prefix `[0]`, exact native globals
  `[10]`;
* a later actual return201 at index5 from that **same** native store, reaching
  prefix `[0,201]` and globals `[10,12]`;
* constant suffix from index7, token1, prefix `[0,201]`, exact native globals
  `[10,12]`.

`sample_extraction` applies the generic **original** first-step theorem and
proves the extracted index4/token2/store/prefix. `sample_suffix_extraction`
applies generic original suffix extraction and proves the extracted later
native token1/store/prefix, with index at least7. `sample_not_constant_from_first`
explicitly refutes a constant suffix from the first D step. `sampleTrace` is a
witness candidate whose edges are proved, not an evaluator or an assumed run.

Independent global no-D controls use the new actual-native InfiniteTrace
classifier, never finite supported-result exclusion:

* Wrong token1 D is genuinely enabled at the **same actually reached native
  store** `[10]` where the scheduled token is2. A genuine other-token native
  local self-step exists there, but that different configuration is not
  reachable from the original entry. Global no-D follows from actual history
  count/drop and native trace extraction.
* Final-only D is enabled at an actual completed successful native store
  `[10,12,11,10]`; positive pending histories cannot reach that completed count.
* Posttrap-only D is enabled at actual trap store `[10,12,11]`, while the actual
  trap discards the pending0 tail. Both partial cleanup directions are actually
  reached under that D-enabled host; their ranks are `(2,4) → (2,3)`. Successful
  positive histories have count at most2, so global no-D is proved separately.
* No-response has an actual prepared pending configuration and local blocking
  (retained finite API), and independently has no native InfiniteTrace here.
* Empty schedules, including k0 and everywhere-enabled D, have no positive
  pending site; honest k1/k2 singleton tests construct actual native divergent
  instantiations with their own metadata.

The model appends fresh host globals `10+i.val`; this is not `global.set`,
module-global mutation or arbitrary overwrite. Returned adequacy, native D
adequacy and lookup are separate theorems.

## Verification and limits

```sh
lake build --wfail +Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Tests
```

The new tests run with the retained32 focused native/W2 roots. All public
exports are axiom-audited; only `propext`, `Classical.choice`, `Quot.sound` are
allowed. No `sorry`, new axiom or `native_decide`. Exact-head CI, single-attempt
merge clearance and independent actual-merge replay belong to the PR receipt;
reused dependency/unaffected caches are not a from-scratch runtime rebuild.

No predecessor Lean/API/docs, semantics/runtime/host/adapter/ToCore/default-root,
lock or region file is changed. Historical public imports retain their Core
closures, but this proof calls no Core classifier, transport or reverse lift.

Original native trace prefix/store recovery and the separately justified
constant suffix are complete **within this checked family**. No broader
body/carrier/input/layout claim, raw native/Core equality, new cross-language
observer theorem, Python/overall acceptance change, computable extraction or
first-D-implies-constant claim is made. Existing scoped Core/native transport,
divergence and observer agreements remain installed independently.
