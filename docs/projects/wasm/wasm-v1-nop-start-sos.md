# Native V1: actual nop-start preparation and certified finite trace

Continuation of [no-start entry](wasm-v1-no-start-sos.md).
Public API: [NopStart/Thms](../../../Silmaril/Wasm/V1/SOS/NopStart/Thms.lean).

## Fixed-module admission, not a general start runner

`sourceModule` is an import-free module with one `[] → []` type, one defined
function at type index zero, no locals, body `[nop]`, and start function index
zero. There are no other definitions, segments or exports. `valid` proves the
existing native declarative `ModuleValid` judgment, including the start type.
The API intentionally takes **only an arbitrary input store**, not an arbitrary
module: syntactic admission is fixed by the named module. No raw-module
recognizer or arbitrary imports are hidden behind it.

`prepare_exact` proves existing native `prepare? before sourceModule []` returns
exactly `prepared before`. This equation justifies every defined store/instance
field; the proof does not assume a manufactured preparation result. Native
allocation appends one `.wasm` function closing over the exact allocated module
instance; its fresh address is `before.funcs.length`. The function-address
frontier advances by one. Tables, memories and globals remain exactly unchanged.
The prepared module has the singleton void type and singleton fresh function
address; its real start code is `[invoke fresh]`.

The theorem holds over any raw input store and any host relation: no store
well-formedness is asserted, and the selected fresh defined function has no host
calls. No existing function in the input store is invoked.

## Actual start and native reductions

`initial_eq` identifies exactly the native Instantiation initial configuration:
prepared store, outer frame with no locals and the prepared instance, and the
actual fresh invocation. This is not the separate embedder `invoke` frame and
not a synthetic start.

The four public native `Step` proofs use existing constructors, in order:

1. `invokeWasm`: invoke fresh → frame 0 containing label 0 containing `nop`;
2. `frame (label (pure nop))`: remove the actual `nop`;
3. `frame (pure labelDone)`: finish the empty label;
4. `pure frameDone`: finish the empty void frame.

Every intermediate state retains the exact prepared store and outer frame. The
inner frame has no arguments or locals and the allocated module instance.
`trace_prefix` proves native finite traces to all staged residuals. `run_sound`
connects each bounded result to the **actual** native start configuration.
`instantiated` combines module validity, empty import matching, real preparation
and that native trace into a successful existing native `Instantiation` witness.

This is forward certification of a finite path, **not** an iff with all possible
native runs or outcomes. Successful-outcome reflection, uniqueness of the native
start trace, and exclusion of every alternative native trap/divergent run are
not proved here. Those require native inversion along invocation and nested
frame/label states; the existing `Step.invoke_inv` and frame inversion are the
next proof boundary. No adapter reflection theorem is substituted.

## Fuel and controls

`run` is a certified staged trace for this single module, not a generic instruction
stepper. Bounds 0, 1, 2, 3 and 4 report `fuelLimit` with their exact residuals.
Bound 4 has completed all reductions but has not observed the result. Bound 5
(and larger bounds) observes the void return. Fuel does not bound preparation
and is never called divergence.

The fixed successful preparation/path produces neither admission/preparation
failure, blocked nor trap diagnostics. No such outcomes are fabricated to widen
the runner. Its exact preparation theorem and native witness establish success
for this domain. Tests retain the distinct existing controls:

- the no-start wrapper rejects this real start module as `admissionFailure`;
- a zero-page-memory/one-byte data segment reports `preparationFailure` there;
- positive-arity empty frame is `blocked` in FrameTrap;
- singleton trap is `trapped`, not success;
- standalone source `nop` is `outside` that older guarded FrameTrap profile;
- the previous no-start tests are separately rebuilt unchanged.

These controls do not assert this fixed runner handles those other inputs.

## Verification and frontier

Pinned main: `eb9a44d5faf7bedfa124c790d5068d00812ba50a`.
No shared runtime, host, ToCore, default exports, dependencies or older SOS module
is changed. Only adjacent opt-in definitions/proofs/tests and this scope document
are added. No active native Wasm PR was found in the inspected open-PR list.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.NopStart.Tests Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.NopStart.Tests +Silmaril.Wasm.V1.SOS.NoStart.Tests'
```

All eleven new public theorem boundaries have transitive axiom printouts; only
`propext`, `Classical.choice`, `Quot.sound` are allowed. Controls check exact
fresh address/frontier/closure, every fuel residual and unchanged old outcomes.
Full local `make check` is not claimed.

Smallest generalizations: vary the function body/locals or type/start index while
proving allocation lookup; certify other bodies (explicit return, trap production,
store effects); prove native step/trace reflection on those exact domains; then
connect V1/Lime1/Core transport under compatible host/store hypotheses. This
increment does not complete W1/W2, a general executor, or source-level adequacy.
