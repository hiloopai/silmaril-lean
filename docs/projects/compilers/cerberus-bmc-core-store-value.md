# Cerberus BMC: evaluate a scalar Core store value

[`CoreStoreValue.evaluate`](../../../Silmaril/Cerberus/Bmc/CoreStoreValue/Defs.lean) takes an actual polarized Core action, a Core program, and the concrete `Dynamics.Env` at that occurrence. It evaluates only the **value operand** of a normalized scalar store. The returned `Int` is the payload of a specified loaded integer, not a store result or a write to memory.

| Checked input | Boundary |
| --- | --- |
| Store with a literal `ctype` operand naming a basic signed integer type, and a symbolic pointer operand | The pointer and type are inspected syntactically, not evaluated. Atomic wrappers, non-signed or aggregate C types, and other action constructors are outside this slice. This check says nothing about ABI/ranges, C action legality, or target sorts. |
| RHS annotated `.loaded .integer`, containing either a specified integer literal or a symbol | Only the base-type annotation is erased to `Unit`. The literal payload and symbol are unchanged. Unspecified literals, other values, conversions, arithmetic, constructors, and lets are rejected instead of interpreted. |
| Concrete symbol binding | Core's `evalUpdate` uses `Env.lookup`, so symbol identity is `Sym.key` (digest and number), not printable description. For a symbol `s` the supplied environment must resolve `s` to `.loaded (.specified (.integer n))` to return `n`. Missing, unspecified, differently typed, or bare object values are rejected. |

[`operand_iff`](../../../Silmaril/Cerberus/Bmc/CoreStoreValue/Thms.lean) proves exact agreement with independent operand rules. `evaluate_iff` says that the bridge returns `n` iff the admitted value operand, after erasure, evaluates to the specified loaded integer `n` under Core `evalUpdate`, at **any positive depth**. The bridge calls that evaluator directly at depth one; it is not a second integer evaluator. The admitted literal erases to the same shape as `Elaboration.Constants.loadedInteger`. No arithmetic, conversion, pointer lookup, memory mutation, or evaluation of sequence results occurs.

## Pinned counterpart and integration

At [Cerberus `b3e11ea3`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a), [`z3_action Store0`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1527-L1538) separately looks up the pointer, translates `wval` via [`z3_pe`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1279-L1291), and computes the flattened type sorts for `IStore`. The [literal translator](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_common.ml#L167-L179) has a specified loaded integer case. The [intermediate conversion](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4774-L4779) retains the translated value in the singleton store, after its flattening helper. This Lean theorem relates the value operand to **concrete Core evaluation**. It does not prove an SMT-sort encoding, a C-to-ABI range bound, or agreement with a model's symbol assignments.

For an action row from [`CoreActionMetadata.generate`](cerberus-bmc-core-action-metadata.md), use the same input body's `occurrences` lookup at the row's path, and evaluate with the concrete environment for that occurrence. The environment must already agree with the intended source bindings at the fixed valuation; the Boolean scope pass does not produce integer environments. The resulting `Int` is the input payload for an evaluated specified scalar write: the `.scalar (.specified n)` case of [`LoadedValues`](cerberus-bmc-loaded-values.md), merged in [#7900](https://github.com/hiloopai/silmaril-lean/pull/7900). The base `CoreStoreValue` module (`Defs`/`Thms`) neither imports `LoadedValues` nor constructs `ValueFacts`; only the separate `CoreStoreValue.Vertex` module below does. Read values, address/span facts, unspecified tags/accessors, implementation bounds, pointer/sort translation, and ABI facts stay outside this pass.

## At a generated vertex

[`CoreStoreValue.Vertex`](../../../Silmaril/Cerberus/Bmc/CoreStoreValue/Vertex/Defs.lean) is a separate module that additionally depends on `CoreActionMetadata` and `LoadedValues`. It makes the occurrence lookup above a vertex-level relation. `occurrence e g v` is the Core occurrence at the vertex's position in `occurrences [] e`. For a successful `CoreActionMetadata.generate`, [`occurrence_row`](../../../Silmaril/Cerberus/Bmc/CoreStoreValue/Vertex/Thms.lean) proves from the existing `generate_exact` that this occurrence has the vertex's row path, its supplied ID, and the `Classifies` rule of its entry. `value` evaluates that occurrence's store operand with `evaluate`, in an environment supplied per path. `value_eq_some_iff` restates `evaluate_iff` at the vertex, and `value_form` shows that an evaluated vertex is a store entry. `write` wraps the result as `LoadedValues.Write.scalar (.specified n)`.

The tie to `BaseWitness.ValueFacts` goes through the existing [`LoadedValues.Snapshot.facts`](cerberus-bmc-loaded-values.md). `facts_of_value` shows that if a snapshot's write at `v` is `write … v` and `value … v = some k`, then:

- `wholeWriteUnspecified v` and every `indexedWriteUnspecified r v` are false;
- `readEqIndexed r v` holds exactly when the snapshot's read at `r` has payload `.specified k`.

`facts_of_value` and `facts_of_write` are snapshot theorems: neither assumes that `generate` succeeded. Reading `k` as the evaluated operand of the store that the generated vertex `v` came from requires `occurrence_row` and `value_eq_some_iff`, both of which take the premise `generate … = some g`.

Still assumed:

- the per-path concrete environment, and that it matches the intended valuation, including in inactive arms;
- the occurrence IDs;
- the snapshot's spans, read payloads and bounds;
- that the snapshot actually uses `write` at that vertex.

Read-side fields (`readSpecified`, `integerRange`), widths and ranges, unspecified writes, arrays, memory behaviour, and SMT/native correspondence are outside this step. `write` is `none` at non-store vertices and at stores whose operand does not evaluate, so `LoadedValues.build` coverage still rejects such store vertices.

The [regression](../../../tests/cerberus/BmcCoreStoreValue.lean) checks negative literals, changing concrete symbol values with equal keys, rejection of missing and wrong-shaped values, and correspondence of evaluated payloads with the IDs from two actual Core store occurrences.

```sh
lake build --no-cache --wfail +Silmaril.Cerberus.Bmc.CoreStoreValue.Thms \
  +Silmaril.Cerberus.Bmc.CoreStoreValue.Vertex.Tests +Silmaril.Cerberus.Bmc.CoreStoreValue.Vertex.Audits \
  +tests.cerberus.BmcCoreStoreValue +tests.cerberus.BmcCoreActionMetadata \
  +tests.cerberus.BmcConcreteSelection
bash scripts/check-layout.sh
```
