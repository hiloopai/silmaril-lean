# Native V1: compositional prepared nop-list start family

Continuation of [actual-start inversion](wasm-v1-start-inversion.md).
Public API: [NopFamily/Thms](../../../Silmaril/Wasm/V1/SOS/NopFamily/Thms.lean).

## Actual admitted module family

For every natural `n`, `sourceModule n` has one `[] → []` type, one defined
function with no locals and body `List.replicate n nop`, and start index zero.
It has no imports, exports, globals, tables, memories or segments. Admission is
by this structured module family, not a raw-module parser or validation oracle.
`valid n` proves existing native declarative validity for every family member.

For every raw input store, `prepare_exact` proves the **existing native**
`prepare? before (sourceModule n) []` returns exactly `prepared before n`.
It appends the defined function closing over the allocated instance, at fresh
address `before.funcs.length`; that frontier advances by one. Other store
components remain exact. The instance contains the void type and fresh address,
and actual prepared start code is `[invoke fresh]`. No synthetic start,
caller-supplied imports or assumed preparation outcome is used. Host relations
are arbitrary but unused by these defined bodies; no raw-store validity claim
is needed. The `n=1` module and preparation are definitionally equal to the
previous fixed NopStart fixture.

## Compositional native proof and counts

`StepsN host count a b` counts derivations of the **existing native Step**, not
a new computational step relation. It has reflexive zero and Step-cons rules.
The public API provides erasure to existing native `Steps`, count addition by
composition, and lifting under any Step-preserving configuration map.

`nops` removes `n` source nops in front of an **arbitrary administrative tail**
in exactly `n` native transitions. The family proof actually uses that lemma,
lifts it through native label and frame contexts with `StepsN.map`, composes
label/frame completion using `StepsN.trans`, then prepends the actual native
fresh invocation. Thus `trace` constructs a native witness with exactly `n+3`
reductions from the real prepared initial configuration to the exact void result:

- one native invokeWasm;
- `n` nop reductions under the actual frame and label;
- one labelDone;
- one frameDone.

`instantiated` erases that counted witness and combines native preparation,
validity and empty import matching into existing native Instantiation. Whole
store, module instance and outer module frame remain exact.

## Staged residuals and fuel

The runner carries a phase whose `config before n phase` retains exact native
state. Only `.invoke` denotes the actual family entry; body phases are reusable
local configurations, not additional claimed prepared entries. `advance_step`
certifies every staged transition, and `run_sound` erases every bounded runner
prefix to native Steps. `run_prefix` states that invocation plus `used ≤ n`
nop reductions leaves exactly `n-used` nops under the frame/label. After label
completion the frame phase remains; completion leaves the done configuration.

`run_limit n` states that `n+3` attempts have completed the reductions but still
report `fuelLimit`. `run_return n extra` observes returned at `n+4+extra` attempts.
The extra attempt is an observation, **not** a native transition. Zero fuel
retains the initial phase. A fuel limit is never called divergence.

The successful structured family does not invent admission/preparation failure,
blocked or trap outcomes. Real preparation is proved successful for it. Tests
retain the no-start rejection of actual start modules, real segment preparation
failure, and trap observations in the older profile. A tail-composition control
ends at `[trap]`, not success: arbitrary-tail composition does not erase or
reclassify the residual. No trap-producing start is added in this increment.

## Exact proof cut

The count is the exact length of the **constructed native witness**, not a lower
bound or necessary length for every native execution. No family-wide native
successor inversion, unique terminal outcome, native trap/divergence exclusion,
or Instantiation iff is claimed. The previous singleton StartInversion results
remain unchanged and continue to apply to `n=1`. Generalizing native nop-prefix
inversion and lifting it through arbitrary remaining-body label/frame states is
the next boundary for family-wide reflection. This is not W2 transport or an
unrestricted native executor.

## Verification

Pinned fresh main: `1e69c4ffe788383048414989f1756d3f50b6a4af`.
No runtime/host/ToCore/default exports/dependency locks or preceding modules are
changed. No overlapping native Wasm lane appeared in the inspected open PR list.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.NopFamily.Tests Silmaril.Wasm.V1.SOS.StartInversion.Tests Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.NopFamily.Tests +Silmaril.Wasm.V1.SOS.StartInversion.Tests +Silmaril.Wasm.V1.SOS.NoStart.Tests'
```

All thirteen public theorem boundaries have transitive axiom printouts, limited
to `propext`, `Classical.choice`, `Quot.sound`. Tests cover zero/one/five nops,
`n=1` agreement, exact allocation/closure/frontier, intermediate residuals,
completed-but-unobserved return, observed return and tail composition. Prior
inversion/no-start tests are rebuilt unchanged. Full local make check is not claimed.
