# Scoped typed replay through the loaded-value recognizer

This opt-in extension of the [dependency table](cerberus-bmc-typed-replay-table.md) checks a closed recognizer fact in the same later tracked query. It uses the original proof, installed queue, and tracker, with no extra query, proof lookup, or per-node observer. The native observer is the attribution boundary; Lean checks the submitted table's semantic replay, not a match against the raw proof text.

## Capture and check

Apply [typed-or-scoped-replay-v1.patch](../../tools/cerberus-bmc/typed-or-scoped-replay-v1.patch) on top of the full dependency-table overlay stack. Rebuild the pinned Cerberus (`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`, Z3 4.13.3). Run the existing `global-reader-branch.c` profile with the v4 co-capture options and `SILMARIL_BMC_TYPED_OR_SCOPED_TARGET=698`. The target is a proof-local ordinal in this invocation, not a numeric AST ID or a cross-process binding. The same v4 frame carries a versioned scoped table in its fourth section. Unsetting the new option reproduces the old v4 bundle.

```sh
python3 tools/cerberus-bmc/split-typed-or-proof-bundle.py \
  "$out/typed.dag.bundle" "$out/packet.dag" "$out/later.z3-proof" \
  "$out/asserted.sexp" "$out/scoped.sexp"
lake build --wfail +tests.cerberus.BmcScopedReplay +tests.cerberus.BmcReplayTable
a=tools/cerberus-bmc
lake env lean -DwarningAsError=true --run "$a/CheckScopedReplay.lean" \
  "$out/packet.dag" "$out/asserted.sexp" "$out/scoped.sexp" 698
python3 "$a/test-scoped-replay.py" "$out/packet.dag" "$out/asserted.sexp" "$out/scoped.sexp"
```

The shared evaluator interprets ordinal 0 of the checked `Loaded_Int` schema as `specified_Int`, and its recognizer as `GuardBinding.Semantics.Loaded.isSpecified`. Loaded equality and the two recognizer applications use the same operand denotations. `recognizer_agrees` records local agreement with the existing typed SMT evaluator when the operand has the same denotation; it does not identify all packet terms or all installed inputs with that evaluator. The importer checks declaration role and sort and joins the recognizer arguments to the exact ordered parent references. Native constructor and recognizer ordinals are determined by live declaration equality. The term extension admits only typed Boolean negation and equality over earlier references, not new declarations or asserted atoms.

`Scoped.validate_sound` proves one table invariant. Every row holds under the installed-input and tracker assumptions and the local context recorded for that row. The checker reuses the core rules and computes inherited contexts from checked parents. Assertion rows have empty contexts. A local hypothesis is recorded as an ordinal and typed term reference. The datatype conflict requires the exact negated recognizer hypothesis and a checked closed equality with the matching specified constructor; `false` retains the hypothesis in its context. Discharge consumes a proof of `false` under precisely the singleton complementary hypothesis, which must refer to this conclusion's exact recognizer reference. Selecting a result requires an empty local context. Unsupported theory rules and other scoping forms reject; a native theory annotation is not itself evidence.

## Actual replay and next boundary

Two pinned captures produced identical bundles (SHA-256 `d2e2af22d4ca2227593f83ad993ffbe8e6ef3554b84a539a5ae473e9799bb9f8`) and scoped tables (`d763fd45a85add9324f24e82f88d3360a2f2dfe66fcd5a5feec81b8d4240a759`). The DAG, raw proof, and asserted sections were byte-identical to the unscoped capture. Lean accepted 72 rows, ending at context-free ordinal 698, typed ref 603.

| Ordinal | Checked step | Local context |
|---|---|---|
| 700 | Same specified recognizer on both `Loaded_Int` operands of 701 | empty |
| 708 | Local `¬isSpecified(r)` | 708 |
| 707 | `datatype` conflict: 708 and 702 (`specified_Int 17 = r`) entail `false` | 708 |
| 706 | Discharge 708 to conclude `isSpecified(r)` | empty |
| 705 | `iff-true` on 706 | empty |
| 699 | Boolean transitivity of 700 and 705 | empty |
| 709 | Exact Boolean rewrite `(p = true) = p` | empty |
| 698 | `mp` with both 699 and 709 | empty |

Controls reject choosing 708 or 707 as the closed result, importing 708 as asserted, selecting a copy of 708 obtained through ordinary rules as closed, discharging the wrong formula or a non-conflict, substituting the wrong equality parent/constructor or recognizer, and replacing the checked rewrite parent of `mp`.

The next consumer, **694**, is a unit resolution using 695 and 698. With `p = isSpecified(l)` and `q = (n = get_Int(l))`, installed slot 167 already provides node **696**, `¬p ∨ (p ∧ q)`. Unchecked rewrite **697** changes the inner conjunction to `¬(¬p ∨ ¬q)` under that disjunction. Node **695** uses 696 and 697 by `mp`; **694** removes `¬p` using 698 to conclude `¬(¬p ∨ ¬q)`. These are three additional native rows; a replay extension would need exact recursive Boolean wrapping/identity for that rewrite and a typed unit-resolution check. Capturing target 694 currently fails closed without a bundle. No refutation, verified UNSAT, or default change is claimed.
