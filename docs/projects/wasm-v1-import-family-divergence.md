# All-cardinality actual Core global divergence

API: `Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Thms`.
Tests/audits: `Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Tests`.

This independently closes the **Core global divergence** deferral of the
[finite necessity slice](wasm-v1-import-family-finite.md). The domain is unchanged:
every `k < 2^32`, `List (Fin k)` schedule, original contiguous distinct void
imports/token carrier `Fin k`, defined void start k, canonical input,
`Profile.spec`, and the stated numeric/trap returned-reply image.

## Exact pending head and reached store

Returned `ImportFamily.Adequate` and precise `ImportFamily.Lookup` stay separate
from the new `DivergenceAdequate`. The latter equates actual host-D permission
with D **only at successful histories having a positive pending schedule**.

`ReachedD R D hk schedule` means there exist i, remaining, prefix and actual
reached Core store s such that:

```text
History R hk schedule (i :: remaining) prefix s  and  D i s.
```

The token is the actual pending `Fin k` head, not another token at that store.
An enabled D at a completed/final or post-trap store is not enough. The history
has only successful values replies; a trap cannot advance it to the next call.
`EligibleD` additionally identifies this condition at the actual parked
`Control k`; its other phases are ineligible.

Next-unresolved identity lookup and the existing successful-nonfinal
`LookupAfter` implication are unchanged. Neither WF/type-frontier preservation
nor adapter compatibility is substituted for precise identity. Cleanup and
completed states require no new function lookup.

## One actual-step rank, no cardinality split

The installed `ImportFamilyFinite.Control`/`Admitted`, actual-step inversion and
strict arbitrary partial trap cleanup are reused, without predecessor edits.
For **every k**, the same stage/residue functions apply:

| Actual phase | Major stage | Minor residue |
| --- | --- | --- |
| admission `call k` | 2·schedule.length+4 | 0 |
| Wasm invocation | 2·schedule.length+3 | 0 |
| body | 2·remaining.length+2 | 0 |
| parked host | 2·tail.length+3 | 0 |
| trapped prefix/tail | 2 | prefix.length+tail.length+1 |
| result frame | 1 | 0 |
| done | 0 | 0 |

`descent` treats **every actual Step**: it strictly decreases this lexicographic
pair, or its destination is the SAME control and the actual source is an
eligible pending D site. Returned and trap transitions decrease even when a
D alternative is also enabled. `noneligible_descent` removes the exception at
ineligible controls. `reachable_descent` explicitly reuses the installed
all-entry `admitted_reachable` closure at an arbitrary actual reached state.

Partial prefix removal and partial tail removal both strictly reduce residue;
no atomic trap-clear assumption is made. The major decrease at a host trap
allows arbitrarily large returned prefixes/tails. No Bool rank/cardinality table
is copied and there is no `cases k` proof.

`no_divergence` **unfolds the actual InfiniteTrace** and applies nested strong
induction on these two naturals. A finite no-finish theorem, blocking, local
terminality, successful trace, or fuel is not used as a global negative proof.

The positive direction is independent: `reached_site` composes a genuine
successful-history execution with the actual call rule; `site_divergence`
builds an actual host-D self-step under prefix/tail/LABEL/FRAME and a constant
infinite trace. The real finite prefix is prepended via `InfiniteTrace.of_steps`.

`divergence_iff` is global Core divergence iff `ReachedD`.
`admitted_divergence_iff` applies to **every actually admitted Core entry** using
the installed real admission inversion. `behaviour_iff` combines this independent
infinite proof with the installed finite iff for the **existing Core** may
observer. No custom observer or native/Core agreement theorem is introduced.

## Nonvacuous controls

The updating model permits an actual returned reply/store update OR independent
D at the token/current-global-count. Both returned and D adequacy are separately
discharged for all k/replies/D/schedules; precise lookup is separately inherited.
`updating_history_count` and `updating_history_drop` tie successful histories to
the exact original schedule position, not merely some same-store token.

* k0/empty schedule excludes D even under everywhere-enabled policy. Actual
  singleton k1/token0 and k2/token1 divergence are constructed.
* **k3 `[0,2,1,0]`:** actual middle token2 is reached with prefix[0],
  globals[10], empty callee arguments, and remaining calls1/0. Its actual D
  self-step supplies the infinite suffix and global divergence. All three
  imported functions remain distinguishable. With empty replies, actual
  success at[10,12,11,10] and divergence coexist (may semantics).
* **Wrong-token same store:** token1 really permits D at the actual reached
  count1 store, but the scheduled token2 does not. There is a genuine local
  OTHER-token configuration self-step, **not a reachable step of the actual
  scheduled prefix**. Exact schedule-position inversion excludes an eligible
  site; the infinite-trace rank then excludes global divergence. Independent
  finite necessity still excludes every word-policy finite finish; neither
  failure nor the raw nonvoid frame is used to derive no-divergence.
* **Final-only D:** for every k/schedule/reply, count=total length cannot be
  positive pending. A k3 completed history and actual empty success coexist
  with genuinely enabled final-store D; global no-divergence follows from the
  rank theorem, not completion alone.
* **Post-trap D:** actual third token1/count2 traps, clearing prefix[0,201] and
  skipping final0, at store[10,12,11] where host-D is genuinely enabled.
  Successful histories cannot pass that trap. The actual finish uses BOTH
  partial-prefix and partial-tail cleanup steps (residues4→3→2), while D stays
  enabled at the post-store. Global exclusion uses actual infinite-trace
  necessity, not this finite finish.
* **No response:** real preparation/admission and reached singleton invocation
  are retained, and `absent_no_divergence` now excludes actual infinite traces
  from every admitted entry. Blocking alone was not used to infer it.

Fresh global append is not `global.set` or module-global overwrite. All9 Lean
modules are new; no runtime, host, semantics, adapter, ToCore, region, lock,
default-root or predecessor proof/API changes are required.

Native D, raw native necessity, adapter reflection/reverse lifts, native/Core
public-observation equality, other bodies/carriers/initial stores/profiles,
import alias/reordering and unrestricted Wasm/W2 remain outside this slice.

The [portable finite bridge](wasm-v1-import-family-transport.md) subsequently
adds consistent returned lifting and erased-store finite reflection through both
finite adapters. The [native divergence/existing-observer successor](wasm-v1-import-family-native-divergence.md)
now closes the scoped native D and existing native/Core observer deferral under
both forward contracts, precise lookups, consistent ReplyLift and SEPARATE DLift
at every SAME already-selected actual native history endpoint/head token/store.
It constructs actual native prefixes/infinite traces and uses both infinite
adapters plus this independent Core classifier for necessity. Native eligible
sites are existential reconstructions, not original raw-trace extraction.
Native raw necessity, raw cross-language equality and arbitrary Wasm remain
unclaimed.

## Reproduce

With repository-pinned public dependencies/toolchain:

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Tests'
```

Audit all45 new public theorem closures plus the retained28 focused roots.
Installed replay freshly rebuilds all9 new modules; any reuse of dependency or
unaffected library/native/runtime caches must be disclosed.
