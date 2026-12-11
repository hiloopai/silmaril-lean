# Native V1: real prepared nop-prefix unreachable starts

Continuation of [nop-family inversion](wasm-v1-family-inversion.md).
Public API: [TrapStart/Thms](../../../Silmaril/Wasm/V1/SOS/TrapStart/Thms.lean).

## Genuine module and instantiation boundary

For each natural `n`, `sourceModule n` is import-free and has one defined
`[] → []` function with no locals, body `replicate n nop ++ [unreachable]`, and
start index zero. Existing native declarative validation is proved for the
whole family. The native unreachable validation rule admits this void body.
No source module parser or arbitrary-module admission checker is claimed.

`prepare_exact` proves existing native `prepare?` succeeds over **any raw input
store**, appending the defined function with its actual allocated module closure
at fresh address `before.funcs.length`. The function frontier advances by one;
other store regions remain exact. The instance retains the singleton void type
and fresh function address. Actual initial start code is `[invoke fresh]` under
the module frame, as in native Instantiation, not a synthetic embedder entry.
There are no arbitrary imports or host calls; host relations are unused.

Existing native `Instantiation` already includes trapped start outcomes. No
shared definition edit or alternative relation is necessary. Its native
preparation premise and actual start Steps are used directly by these proofs.

## Native trace and inversion

The certified trace contains exactly `n+4` reductions:

1. native fresh defined invocation;
2. `n` nop reductions under the actual frame/label;
3. native pure unreachable creates trap inside that label;
4. labelTrap propagates to the inner frame's singleton trap;
5. frameTrap propagates to the top-level singleton trap.

The list has `n` reductions in item 2; total is `1+n+1+1+1`, not the number
of numbered items. The counted trace reuses `NopFamily.StepsN` and its erasure
to existing native Steps. Nop successor inversion reuses the generic
`FamilyInversion.framed_nop_prefix` with the actual unreachable suffix.
Singleton-unreachable inversion is additionally exposed for reuse.

Every intermediate phase was checked against **all existing native constructors**.
Incompatible pure frame/label rules are excluded by first-redex analysis; a
singleton trap has no native internal step. `step_iff` gives exactly the staged
successor at every phase. Empty-context wrappers remain derivable but change
neither successor nor execution length. `no_stutter` excludes self-steps.
There are no genuinely distinct native successors on this slice.

`terminal_iff` makes singleton top-level trap the only terminal phase; it is not
blocked or successful return. Every counted native prefix conserves executed
plus remaining native rank, so `maximal_length` gives **every** finite maximal
native path exactly `n+4` reductions and exact trap residual. `terminal_result`
fixes any finite native result to the exact prepared store, outer module frame
and `.trap`. `instantiation_iff` lifts this to the existing native relation in
both directions. Successful `.values` outcomes are excluded.

`no_divergence` excludes actual infinite native traces by rank induction on
native successor inversion. It is not inferred from runner fuel, a finite
witness alone, or assumed deterministic semantics in general.

## Failure, trap and fuel are distinct

This structured valid family always prepares successfully. Its native trap is
produced **during execution**, not preparation rejection or segment failure.
The old no-start wrapper intentionally rejects these start modules at admission;
that rejection does not mean native preparation failed. The separate valid
zero-page-memory/one-byte-segment example still has actual preparation failure
and no native Instantiation result, as certified by the unchanged NoStart tests.
No rollback behavior for embedders is claimed.

The runner retains exact residual phases/configurations. Bounds `n+4` have
completed the native reductions but still report `fuelLimit`; `n+5+extra`
observe `.trapped`. The additional observation is not a native transition.
Zero fuel retains the invocation. Positive fuel at a nested trap continues native
propagation until the top-level trap can be observed. Fuel limit is not divergence.
Only `.invoke` is the actual prepared entry; other phases are local residuals.

Tests cover zero and three nops, exact stage/fuel frontiers, fresh allocation,
actual trapped Instantiation, exclusion of void success, redundant context
wrapping, prior admission/preparation failure controls, and unchanged successful
nop-family results. The old success and inversion test roots are rebuilt unchanged.

## Reproduce and scope

Fresh pinned main: `e83ce16a7a2d9bdf310e5049c2e0764dea5fb0cb`.
No shared runtime/host/ToCore/default exports/dependency locks or preceding
modules are changed. No overlapping native Wasm PR appeared in the inspected
open list.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.TrapStart.Tests Silmaril.Wasm.V1.SOS.FamilyInversion.Tests Silmaril.Wasm.V1.SOS.NopFamily.Tests Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.TrapStart.Tests +Silmaril.Wasm.V1.SOS.FamilyInversion.Tests +Silmaril.Wasm.V1.SOS.NopFamily.Tests +Silmaril.Wasm.V1.SOS.NoStart.Tests'
```

All fifteen public theorem boundaries have transitive axiom printouts restricted
to `propext`, `Classical.choice`, `Quot.sound`. Full local make check is not claimed.
Remaining frontier: richer bodies and trap instructions, explicit return,
store effects and host interactions; other signatures/indices/imports; W2
transport under actual store/host hypotheses. These exact trap/outcome/length
results cover only this genuine prepared family, not unrestricted native Wasm.
