# Native V1: exact successor inversion for the prepared nop-start

Continuation of [the real nop-start trace](wasm-v1-nop-start-sos.md).
Public API: [StartInversion/Thms](../../../Silmaril/Wasm/V1/SOS/StartInversion/Thms.lean).

## What changed in the claim

The earlier increment certified one path and explicitly left alternative native
successors, traps and divergence open. This increment proves inversion against
**all derivations of the existing native `Step`** on that path. It adds no new
execution relation, executable behavior, runtime, ToCore adapter or default export.
The genuine `NopStart.prepared before` store and instance remain justified by
`NopStart.prepare_exact`, not assumed outcomes or a synthetic trace.

## Reusable local lemmas

- `invoke_successor`: singleton invocation with an actual `.wasm ft instance fn`
  lookup has exactly the native frame/label successor, retaining store and outer
  frame and zero-initializing the defined locals. The source has no arguments.
  This is conditional on an existing Step; it does not assert progress for an
  ill-typed signature or more than one result.
- `nop_successor`: singleton source nop has exactly empty-code successor with
  unchanged store and frame.
- `label_nop_successor` and `label_empty_successor`: exact singleton label
  successors, preserving all surrounding state and label metadata as applicable.

The proofs induct over actual native Step constructors, use the existing
frame/label inversion APIs, and rule out incompatible pure reductions by their
first non-value instruction. No other topic's Proofs/Raw internals are imported.
The helper for singleton contexts uses the fact that the nested derivation
must genuinely step; empty redex lists cannot step.

## Redundant context derivations versus state transitions

The native context rule can wrap a derivation with empty value prefix and empty
tail. Such a contextual derivation is explicitly constructed in the controls.
It has the **same source and successor judgment**, not a new state transition.
No claim is made that proof objects are distinct (Lean's Prop proofs are
irrelevant). Repeating such wrappers is not native execution stuttering.

For each actual stage `i < 4`, `step_iff` states

```
Step host (NopStart.state before i) next
  iff next = NopStart.state before (i + 1)
```

`terminal_no_step` covers stage 4 and `no_stutter` rules out native self-steps
at all five reached states. There are no truly distinct successors on this
slice. These statements quantify over every host relation and every raw input
store: the newly allocated defined function never calls the host. They do not
assert determinism of native V1 in general.

## Finite outcomes and actual divergence

`reachable` characterizes every finite reachable state as one of those five
exact configurations. `terminal_result` fixes any finite result's whole store,
outer frame and ordered outcome to the prepared store, actual outer frame and
void values. Hence alternative native traps and nonempty values are excluded
on this fixed path, including attempts to change residual state.

`no_divergence` excludes an **actual infinite native Step trace**: unfold its
first transition, apply exact stage-0 inversion, repeat through stages 1–3,
and contradict stage-4 terminality. It is not inferred from executable fuel
exhaustion, a finite witness alone, or assumed fairness.

`instantiation_iff` lifts this to the existing native Instantiation relation:
exactly the prepared store, prepared module instance and void result are
possible, and the earlier witness supplies the converse. Native preparation
is unique by its actual executable equation; no manufactured allocation or
assumed result enters the proof. The fixed module is independently proved valid
by NopStart, and its import list is genuinely empty.

## Scope, controls and verification

Fresh pinned main: `7095e4a21c6ed017401a43611e784a2f26aa029b`.
No runtime/host/ToCore/default exports/dependency locks or preceding SOS modules
are changed. No overlapping native Wasm PR appeared in the inspected open list.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.StartInversion.Tests Silmaril.Wasm.V1.SOS.NopStart.Tests Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.StartInversion.Tests +Silmaril.Wasm.V1.SOS.NopStart.Tests +Silmaril.Wasm.V1.SOS.NoStart.Tests'
```

All eleven new public theorem boundaries have transitive axiom printouts;
only `propext`, `Classical.choice`, `Quot.sound` are allowed. Tests include a
redundant context derivation, exact framed nop/label successors, no self-step,
no reachable trap, no trapped Instantiation, and actual infinite-trace exclusion.
The unchanged prior tests retain exact preparation/frontier, per-fuel residuals
and admission/preparation/blocked/trap/outside controls. Full local `make check`
is not claimed.

Remaining frontier: arbitrary module bodies, locals/type/start indices and
arguments; source trap production, host/store effects; matching general
executors; W2 transport and reflection on actual store/host domains. The new
reflection/outcome/divergence results apply only to this real prepared fixed
module, not unrestricted Wasm execution.
