# Core installation and local Create for the lifetime probe

This is the standalone [Load 5 / Kill 4 probe](cerberus-bmc-lifetime-join.md),
not the writable-global branch fixture. The Raw prefix now stops at the
reader Load operand environment, without executing that Load or returning.
Neither `BodyRead.Prepared` nor the post-pop model observer is used.

An opt-in capture exports the actual typed global definition, `read_g`
procedure, and loaded-integer converter **before** the BMC transformations.
It also records the two corresponding Create rows after SSA/Z3 translation:

| Root and Create path | SSA annotation | Actual translated allocation |
| --- | ---: | ---: |
| Global initializer `g`, `[0]` | 1 | 1 |
| Reader `read_g`, `[0,0,0]` | 107 | 2 |

The second export reads `BmcZ3`'s actual translation maps, not the debug printer:
it requires a positive Create, a singleton `ICreate` action-map row,
and its expression-map pointer with the live PNVI constructor, that row's
allocation numeral, and the metadata base by `Expr.equal`. It checks the
metadata prefix against the actual Create prefix. Lean compares the roots,
paths, and source-prefix symbol keys to the decoded source (for the local
Create, `[read_g, local]`, including the actual binder key). It rejects moving
the local origin onto allocation 1. This is a bounded origin check, not a
general verification of BMC inlining, SSA, or emitted action semantics.

## Checked Raw prefix

[`BmcLifetimeOrigins.lean`](../../tests/cerberus/BmcLifetimeOrigins.lean)
decodes the exact source capture, uses `GlobalReader.Initializer.erase` for
the initializer, and erases only type payloads in the retained reader and
converter. The converter is supplemented with the pinned Raw implementation
from `benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz`, as in
the existing operational comparisons; the adopted loaded-integer converter
is itself checked by `ConvInt.isConvLoadedInt`. No pointer is taken from the
solver model or supplied in the Raw initial environment.

- From `Core.Dynamics.initial`, a 90-step Raw prefix has just `Create; Store`
  memory events. The preceding `.globalResult` frame receives the actual
  returned pointer. The reached environment binds `g` to that pointer, and
  `Initializer.checkFootprint` certifies a live initialized signed `int` with
  value 17. The Raw origin is `(0, 281474976710648)`.
- Enter the decoded zero-argument reader explicitly from that initialized
  environment and memory (the library input has no `main`). After 13 steps,
  the only memory event is `Create`, and the actual local strong bind has
  received the returned allocated pointer `(1, 281474976710644)`. Check that
  its ID is the pre-Create state's `nextId`, absent from its allocations and
  present afterward. The live global footprint and the absence check imply
  the two Core IDs are distinct. Both labelled reaches use `run_sound`.
- Match the two independently obtained Raw origins to the two checked
  translated rows. Lean verifies the finite origin map `0 ↦ 1, 1 ↦ 2` is
  injective on those origins. It makes **no** Raw/SMT address equality, and
  it does not identify Raw IDs, translated allocations, and action IDs.

## Kill and reader Load operand environments

From the previously reached local strong bind, take 75 steps (only a Store
memory label) to the static Kill. Evaluate its actual pointer expression in
the reached environment; it names the local Create result. Advance three
administrative steps and take the checked `Kill` transition. The local
allocation disappears. `Initializer.checkFootprint` certifies the global slot
at the installed pointer immediately before and after the transition, with
value 17 on both sides. Lean derives `InitializedInt.Preserved` for this
transition, including unchanged bytes and pointer-copy metadata.

From the Kill successor, take 14 steps, with no intervening memory event,
to the non-atomic reader Load. Check the source weak bind of `pure(g)` at
`[0,1,0,0,0]` and evaluate the Load's actual pointer expression in the reached
environment. It is the installed global pointer, and its slot is still live
and initialized. Lean applies the two-origin map to the evaluated operands in
Load/Kill order: `(1, 2)` on the translated side.

## Relation to the installed lifetime pair

A debug-7 replay with the existing `lifetime-vc-v1` and `lifetime-join-v1`
overlays applied after `lifetime-origin-v1` reproduces all five checked-in
artifacts in one invocation (source, Creates, SSA, identity, and VC).
Use the command below with `--bmc_debug=7` and also set
`SILMARIL_BMC_LIFETIME_TYPED`, `CERBERUS_LIFETIME_V1=1`, and
`CERBERUS_LIFETIME_JOIN_V1=1`. The existing join checks Load UID 219 / Event 5
and Kill UID 209 / Event 4. The printed SAT-checkpoint binding slice gives the
four `Translated.Producers` equations; the computed operand provenances are
1 and 2, matching those Events' pointer leaves. The comparison uses origins
only, not the printed SMT address indices.

The live `Expr.equal` chain stops at the existing endpoint pointer leaves and,
separately, the Create metadata bases. There is no live equality check tying
those two Create expression handles to the two RHS handles in the asserted
producer roots (or tying the intermediate alias handles across those roots).
The producer equations above are checked at the printed-model boundary, not
by a live producer-to-endpoint identity check or a Lean replay decoder. No
new observer or conditional API is used to conceal that gap.

## Reproduce

Use the [pinned toolchain](cerberus-bmc-lifetime-capture.md) at
`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`. In a clean disposable checkout,
apply `tools/cerberus-bmc/typed-profile-v1.patch`, `lifetime-typed-v1.patch`,
then `lifetime-origin-v1.patch` from the same directory, and rebuild the BMC
binary. No lifetime-VC, lifetime-join, or post-pop patch is required. From
the Silmaril root use the relative source path:

```sh
export CERB_INSTALL_PREFIX="$CERBERUS_PIN/_build/install/default"
SILMARIL_BMC_LIFETIME_ORIGIN_TYPED="$OUT/origin.sexp" \
  "$CERB_INSTALL_PREFIX/bin/cerberus-bmc" --nolibc --bmc=true --bmc-mode=c \
  --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=8 --bmc_all_execs=true \
  --bmc_output_model=true --bmc_debug=6 --bmc-cat="$CERBERUS_PIN/runtime/bmc/rc11.cat" \
  tests/cerberus/fixtures/lifetime-load-kill.c
cmp "$OUT/origin.sexp" tests/cerberus/fixtures/lifetime-load-kill-origin-v1.sexp
cmp "$OUT/origin.sexp.creates" tests/cerberus/fixtures/lifetime-load-kill-origin-v1.creates
lake build --no-cache --wfail +tests.cerberus.BmcLifetimeOrigins
```

The two enabled standalone replays matched byte-for-byte. With the option
disabled neither origin file was produced; the #9064 export was unchanged in
all runs and normal stdout matched except for wall-clock timing.

- Patch SHA-256: `accf57ad0e8a3ccd4056ae54c7692f098b0e417891a25d2c2f7fde99240f220e`
- Typed export SHA-256: `4cca2ca7fac71f793bf0a6e926226cce3e17bb895bfd2282b5c263ecff92362c`
- Translated Create rows SHA-256: `ce7e257dcfa703e4c0e9e694aa8b86d5b7c7226e8673311a12fdf5925c9ccb4f`
