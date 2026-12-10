# Native V1: family-wide inversion and maximal native lengths

Continuation of [the compositional prepared nop-list family](wasm-v1-nop-family.md).
Public API: [FamilyInversion/Thms](../../../Silmaril/Wasm/V1/SOS/FamilyInversion/Thms.lean).

## Genuine prepared domain

For every natural `n`, the unchanged `NopFamily.sourceModule n` is independently
native-valid, import-free, and has a defined `[] → []` start containing exactly
`n` source nops. `NopFamily.prepare_exact` proves actual native preparation over
any raw input store, with the exact fresh function closure, instance, frontier
and initial invocation. This increment assumes none of the native execution
outcomes. It reuses that actual prepared state, not synthetic preparation.
The host relation remains arbitrary and unused; no store well-formedness or
arbitrary native determinism is claimed.

## Reusable native prefix and context inversion

`nop_prefix` proves that **every derivation** of native `Step` from
`(store, frame, nop :: tail)` has exactly `(store, frame, tail)` as successor.
The administrative tail is arbitrary: it may contain further nops, trap or
unsupported instructions, which are not executed or erased by this one step.

The proof inducts on native Step derivations. Pure rules can only select the
singleton nop redex. In a context derivation, existing first-redex decomposition
and value-prefix injectivity show that the leading prefix is empty and the
nested derivation starts at that same nop. This handles any number of redundant
context wrappers without assuming a canonical derivation.

`framed_nop_prefix` lifts the exact result through a real administrative frame
and label, retaining the whole store, outer/inner frames, arities, continuation
and residual tail. Existing native frame/label inversion and exclusion of
incompatible pure rules justify the lift; no runtime behavior is edited.

## Exact native transitions, not just a certified path

`step_iff` characterizes every native successor of each family phase as exactly
the existing staged `advance`. Phase-to-configuration encoding is injective;
`no_stutter` excludes native self-steps. Redundant empty prefix/tail context
wrappers remain derivable, but yield the same successor. No distinct successor
or genuine stuttering transition exists on this slice. This is about transition
judgments, not distinct Prop proof objects.

`terminal_iff` identifies `.done` as the only native-terminal phase. Every other
phase has an actual native transition. In particular maximality is native
terminality, not runner fuel exhaustion or an assumed successful result.

## Every maximal path and exact count

`rank n` assigns remaining native reductions:

- invocation: `n+3`;
- body with `k` remaining nops: `k+2`;
- frame completion: 1;
- done: 0.

Every actual native step decreases rank by exactly one. `counted` inverts every
native `StepsN` path from a family phase, preserving the equation
`executed + remaining = initial rank` and exact residual configuration.
`StepsN` counts existing Step constructors (not context proof nesting); its
zero/cons representation covers finite native reduction sequences.

`maximal_length` therefore states that **any** native counted path from the
actual prepared invocation whose residual has no native successor has exactly
`n+3` reductions and the exact done configuration. This is now a necessity
result, unlike the preceding witness-only count. The existing constructed trace
supplies existence for all `n`; any finite prefix is bounded by `n+3` through
the same rank equation.

`reachable` handles existing uncounted native Steps. `terminal_result` shows any
finite native result has the exact prepared store and outer module frame and
void values; native trap and nonempty result outcomes are excluded.
`instantiation_iff` combines this with the unique actual prepare? result and the
prior witness to characterize the existing native Instantiation relation in
both directions: exactly prepared store, prepared instance, void result.

`no_divergence` excludes actual infinite native Step traces from every family
phase by strong induction on the native rank: unfold one actual transition,
invert it and descend. This is **not** inferred from runner fuel, finite examples
or a forward witness. The conclusion applies to the prepared entry in particular.
Thus there is no alternative infinite maximal execution of the prepared family.

## Fuel, controls and remaining frontier

The runner and old modules are unchanged. `n+3` attempts still report a fuel limit
with a completed but unobserved result; `n+4` observes returned. The observation
is not an extra native reduction and fuel limit is not divergence. Admission,
preparation failure, blocked and trap controls keep their prior meanings.

Controls specialize necessary maximal lengths for `n=0`, `n=1`, `n=5`; construct
a redundant context derivation; invert a nop/nop/trap prefix; exclude self-steps,
trapped Instantiation and actual divergence; and retain the fuel distinction.
The previous family/singleton inversion/no-start roots are rebuilt unchanged.

Pinned main: `5c407f6962c7218501321338c23ebbf1ce32bef6`.
No shared runtime/host/ToCore/default exports/dependency locks or older SOS files
are changed. No overlapping native Wasm PR appeared in the inspected open list.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.FamilyInversion.Tests Silmaril.Wasm.V1.SOS.NopFamily.Tests Silmaril.Wasm.V1.SOS.StartInversion.Tests Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.FamilyInversion.Tests +Silmaril.Wasm.V1.SOS.NopFamily.Tests +Silmaril.Wasm.V1.SOS.StartInversion.Tests +Silmaril.Wasm.V1.SOS.NoStart.Tests'
```

All eleven public proof boundaries have transitive axiom printouts limited to
`propext`, `Classical.choice`, `Quot.sound`. Full local make check is not claimed.
Remaining frontier: bodies with trap production, returns and store effects;
other signatures, locals, indices or imported hosts; native-to-Lime1/Core W2
transport under actual host/store domains. The new family-wide reflection is
only for this genuine prepared nop-only family, not unrestricted native Wasm.
