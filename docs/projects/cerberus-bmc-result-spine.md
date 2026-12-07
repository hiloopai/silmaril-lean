# Typed Load result spine

`BodyRead.ResultSpine.check` certifies a local result spine in an actual typed
body, not a new admission rule. It selects a named signed-int strong bind,
its bound weak-pointer Load, and the immediate converter return via `Erun`.
The supplied finite equivalence is **local order → emitted Event order**.
The check aligns the Load annotation with the selected local row and the
emitted row at the mapped index. It checks this occurrence, not global
legality of the rest of the event permutation.

## Why the inline entry matters

`BmcInline` substitutes the `Erun` actual into the saved continuation.
`BmcSSA.ssa_e` transforms the entry in `inline_expr_map` but deliberately
retains the old `Erun` argument for debugging. On the actual standalone
probe, the retained argument is key 491 and the receiving binder is key 510.
The post-SSA inline body for Erun 222 is UID 223, with a signed-int converter
argument at UID 226 that uses key 510. Matching the retained argument directly
against the renamed receiver would reject this valid translation.

The new source-only export records precisely that inline-map entry. It does
not read a model, install an assertion, or calculate a receiver from a value.
The Lean checker obtains the converter operand from this entry, verifies its
key against the actual strong binder, and checks these projected equations:

- The selected emitted Load result is the same reference as `expr_map` at the
  Load, its `Ewseq` (right child result), and `Ebound` (body result).
- The unique equality for the receiver in the supplied BindLet projection has
  that result as its RHS. The receiver reference comes from `sym_expr_table`,
  and the inline `PEsym` expression reference must be identical to it.

`Link.bindMember` and `Link.receiver_value` recover the actual binding pair
and the converter operand's evaluation in any interpretation that satisfies
the bindings. `Link.receiver_eq_return` composes with the existing
value-parametric `ReturnJoin.original_eq_primitive` **when** the scalar
reference is linked to that exact installed slice and its assertions are
satisfied. It does not assume equality of the return values. The existing
`ReturnJoin.Core` still describes the six-row installed reader; this does not
identify that reader with the standalone probe.

## Scope and controls

The regression uses the actual retained and inline typed probe, plus a symbolic
projection to test the equation checker under a nonidentity finite permutation.
A wrong Event with the **same scalar reference** is rejected. So are a wrong
BindLet RHS and undoing the inline SSA substitution with all reference IDs
unchanged. No new integer readout or value-agreement fixture is used.

The certificate does not derive the native maps or authenticate their projection.
In particular it does not join the projected emitted scalar to installed
Common `rval`, check queue membership, or link the inline expression's translated
return to an independently matched installed return root. These are distinct
attachments from the local spine. Neither `Prepared` nor Raw execution is
changed. There is no all-model or general source-to-SMT claim.

## Reproduce the typed entry

Use the pinned Cerberus `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`.
Apply `typed-profile-v1.patch`, `lifetime-typed-v1.patch`,
`lifetime-vc-v1.patch`, `lifetime-join-v1.patch`, then
`lifetime-inline-v1.patch` from `tools/cerberus-bmc/` and rebuild
`backend/bmc/main.exe`. The join patch supplies the existing path lookup;
its observer need not be enabled. From the Silmaril root:

```sh
export CERB_INSTALL_PREFIX="$CERBERUS_PIN/_build/install/default"
SILMARIL_BMC_LIFETIME_TYPED="$OUT/typed.sexp" \
SILMARIL_BMC_LIFETIME_INLINE_V1="$OUT/inline.sexp" \
  "$CERB_INSTALL_PREFIX/bin/cerberus-bmc" --nolibc --bmc=true --bmc-mode=c \
  --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=8 --bmc_all_execs=true \
  --bmc_output_model=false --bmc_debug=6 --bmc-cat="$CERBERUS_PIN/runtime/bmc/rc11.cat" \
  tests/cerberus/fixtures/lifetime-load-kill.c
cmp "$OUT/typed.sexp" tests/cerberus/fixtures/lifetime-load-kill-typed-v1.sexp
cmp "$OUT/inline.sexp" tests/cerberus/fixtures/lifetime-load-kill-inline-v1.sexp
lake build --no-cache --wfail +tests.cerberus.BmcLifetimeTyped \
  +Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Return.Thms
```

The two enabled captures agree byte-for-byte; disabling only the inline
export leaves the previous typed capture and normal stdout (apart from
elapsed time) unchanged.

- Patch SHA-256: `af6e4c2a75c66efc7c41496ee7810db871adec23f01b206e90d3f8920c6f3ebc`
- Inline capture SHA-256: `6f4b17e409e9b515d2a4fd72a7400c364d2e14b1d9ca44d375179a5484097af6`
