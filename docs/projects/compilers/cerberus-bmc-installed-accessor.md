# Installed accessor realization for two ordered slots

This bridge uses the existing co-captured later tracked query. It adds no native observer, proof rule, solver call, default, or replacement query. It checks exactly two installed roots in the pinned writable-global reader:

| Slot | Asserted node | Typed root | Formula (`x` is packet ref 602) |
|---|---:|---:|---|
| 167 | 696 | 622 | `¬isSpecified(x) ∨ (isSpecified(x) ∧ n = get_Int(x))` |
| 169 | 690 | 623 | `x = specified_Int(17)` |

The link checks the `Loaded_Int` schema, the existing asserted projection, the exact ordered roots, and the shared packet-local reference of the recognizer, accessor, and constructor binding. `get_Int` is the `(access Loaded_Int 0 0)` declaration role; the similarly spelled accessor associated with the other constructor has a different role and result sort. Matching by name or by a previously observed value is not enough. The lowered syntax uses typed names from the encoded symbol bytes, not parsed proof text.

## Interpretation and checked theorems

`realize` maps reflected loaded and integer constants to one existing `GuardBinding.Semantics.Valuation`. It interprets the accessor using `Valuation.field` on the reflected loaded operand, not an unrelated integer denotation for every application. That function is total: `specified z` returns `z` and `unspecified c` returns the valuation's fixed `getUnspecifiedInt c`. The latter is neither solver-model completion nor a forced default. `accessor_agrees` checks agreement independently of whether the installed `isSpecified` guard is true. Arbitrary fallbacks still describe terms outside the bounded adapter; no equivalence is claimed for arbitrary nested mixed terms.

`slice_agrees` proves, **for every valuation**, that the exact two-slot restriction `SliceInputs` of replay's `InputsHold` holds if and only if both reflected formulas evaluate to true in the existing typed SMT evaluator. `read_payload` then shows that `n`, `get_Int(x)`, and `get_Int(specified_Int(17))` coincide with the binding payload on the accepted packet. This supports reduction and agreement of the two relevant accessor applications under the installed binding. It is not acceptance of the native 687/689 proof nodes or a theorem about a chosen solver model.

## Reproduce

Use the typed DAG and asserted projection split from the [same-invocation scoped or grouped bundle](cerberus-bmc-boolean-replay.md). No overlay beyond that capture is needed:

```sh
lake build --wfail +tests.cerberus.BmcInstalledAccessor
lake env lean -DwarningAsError=true --run tools/cerberus-bmc/CheckInstalledAccessor.lean \
  "$out/packet.dag" "$out/asserted.sexp"
python3 tools/cerberus-bmc/test-installed-accessor.py "$out/packet.dag" "$out/asserted.sexp"
```

On the pinned live packet the checker accepts `167/622` and `169/623`, with payload `17`. The mutations change the accessor domain operand to another existing same-sort reference, switch the accessor role, break the operand join at the binding, reorder the Boolean children, or swap the installed slots. The tests also exercise `get_Int` on an unspecified value with different fixed off-constructor interpretations and a fallback that gives a different integer.

## Still required for actual-query UNSAT

The native observer is the attribution boundary. The lowered evaluator's agreement is kernel-checked under the exact packet link, but actual live-model correspondence for the complete ordered queue and effective tracker is not proved. The two-slot bridge covers neither the other 1,314 slots nor the tracker, arrays, other PNVI/datatype operations, or general nested typed applications. The grouped table still has no checked context-free false root. Full installed-input adequacy and a checked false root remain separate obligations. No UNSAT result was verified.
