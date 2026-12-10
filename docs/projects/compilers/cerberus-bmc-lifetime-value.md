# Standalone lifetime Load value and return

This opt-in replay is for `lifetime-load-kill.c` at the pinned Cerberus revision
`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`. It adds neither a solver assertion
nor a SAT query, and is independent of ordered-candidate extraction. The
[pointer producer join](cerberus-bmc-lifetime-producers.md) and the value join
share the Load's Event identity, not a pointer or an integer value.

## Live checks

| Construction list and zero-based slot | Identity checked |
| --- | --- |
| `mem_bindings[248]` | Common `getRval` applied to the Load 5 Event, equated to the signed-integer wrapper whose payload is the emitted scalar. Load UID 219 has the same scalar in `ILoad` and `expr_map`. |
| `bindings[7]` | The receiver from the typed strong binder and `sym_expr_table` is equated to the exact bound `expr_map` result, the same emitted scalar. |
| `ret_bindings[1]` | The actual return expression is equated to the simplified translation reached by Erun UID 222 through inline UID 223. The converter's specified-value tester uses the exact receiver handle. |

The list slots are found by identity, not by looking for an expected numeral.
`bmc_file` passes all three lists directly to the original `Solver.add` calls.
At **both** acquisitions the native check additionally reads
`Solver.get_assertions` and requires exactly one `Expr.equal` match in the
live solver for each of the three roots. `queue-3` reports that check; the
slots above are indices in the construction lists, not solver-queue indices.
This checks only those three roots, not the whole queue or the solver's
internal simplified form.

At the first enumerated SAT acquisition, the read-only observer runs directly
after `Solver.get_model` and **before** `extract_execution`. The `ret_value`
argument must be identical to the asserted return LHS. The observer retains
the strict ground return and formatted observation, not the model. Immediately
after `extract_execution` it compares that retained value to `execution.ret`,
before the original blocking assertion. The pinned RC11 extractor also reads
with completion disabled; the audit does not rely on extraction's read policy.

The wire has separate `checkpoint-before-enumeration` and
`enumerator-sat-0-before-block` rows. They use **separate model acquisitions**,
not a same-model comparison. Within each acquisition all reads use
`Model.eval … false`, require typed ground observations, and agree at 17 on
this replay. The complete interpretations are neither equated nor required
to differ. In each model, replacing the converter receiver with the distinct
emitted scalar preserves the whole return value and makes the wrong equality
true. The AST matcher still rejects it. The replacement is never asserted.

## Checked wire and trust boundary

[`BmcLifetimeValue.lean`](../../../tests/cerberus/BmcLifetimeValue.lean) joins the
reported AST classes for Common, payload, receiver, return, and both sampled
return arguments, and checks the Event against the exact prior occurrence
receipt. Only **after** checking those identities does it compare the first
enumerated return with the independently run [Raw result](cerberus-bmc-lifetime-origins.md).
The replay verifies that the typed and Create captures match the fixtures
used by that Raw regression. Guards reject a wrong Event, receiver RHS,
return tester, sample handle, model tag, missing queue marker, control alias
and Raw result. A guard also permits
changing just the checkpoint's measured values without changing the enumerated
sample or Raw comparison.

Lean checks the wire's structure, reported class equalities and result
comparison. It does not authenticate live OCaml/Z3 objects, verify the FFI's
`Expr.equal`/AST ID or `Model.eval` implementation, or prove the binding slot
or model origin from bytes alone. The pinned native emitter, original solver
queue/iteration and replay provenance are the trust boundary for those
claims; the Raw observation is trusted as output of the indicated Lean run,
not an arbitrary numeral tagged as Raw. This is scoped to the standalone
probe. It proves neither all-model correctness nor a general connection from
Cerberus source execution to SMT. `Prepared` is unchanged.

## Reproduce

In a clean disposable checkout apply the six patches in the [producer replay
instructions](cerberus-bmc-lifetime-producers.md), then apply
`tools/cerberus-bmc/lifetime-value-v1.patch`. Rebuild the pinned BMC executable.
From Silmaril, with its Lean dependencies built, run:

```sh
tools/cerberus-bmc/check-lifetime-value-v1.sh "$CERBERUS_PIN" "$NEW_OUTPUT_DIR"
```

The wrapper sets `SILMARIL_BMC_LIFETIME_VALUE_V1=1`, checks the existing
captures, runs the Raw regression, and checks `value.trace` with Lean. With
only the value flag off, it produces no value rows and leaves the parent
captures and normal result unchanged. No writable-global or retained-model
observer is required.

- Patch SHA-256: `83b632d333d5df9987c0fbd0d3d89a0998d3b07c9865e87682ab4246fe4af3c1`
- Wire fixture SHA-256: `62da51b579f20851f295442faf03c9f113a40885d6acababc2e51e52cd518e71`
