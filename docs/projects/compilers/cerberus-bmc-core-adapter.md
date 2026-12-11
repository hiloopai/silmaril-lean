# Cerberus BMC: checked Core syntax adapter

[`lower`](../../../Silmaril/Cerberus/Bmc/CoreAdapter/Defs.lean) converts a finite, post-inlining/post-SSA `Core.Expr` into a [`CorePreexec.Body`](cerberus-bmc-core-preexec.md). `lowerPreexec` starts at the root and invokes the existing checked generator. The [Lean theorems](../../../Silmaril/Cerberus/Bmc/CoreAdapter/Thms.lean) show that a successful conversion satisfies the declarative `Lowers` rules and that a returned pre-execution is the generator's output for such a body. They do not prove equivalence to the OCaml implementation or correctness of caller-supplied lowering facts.

For the Boolean predicate subset, the [checked guard producer](cerberus-bmc-core-guard.md) can supply the condition callback from already evaluated symbol bindings. The separate [strict scoped-body entry point](cerberus-bmc-scoped-body.md) can also derive bindings for supported expression-body lets and rejects sequence patterns that bind a result.

## Input contract

- **Paths:** the root is `[]`. Append `0` or `1` for the ordered children of `if_`, `wseq`, `sseq`, or binary `par`. Append `0` for the expression body of `let_` or `bound`. Pure operands and patterns do not get paths. Supply facts for the *same expanded tree*, by occurrence (including both arms of every `if_`); paths are not variable IDs or source locations.
- **Actions:** `Facts.leaf` receives the path and the actual Core action, with its location, annotation and typed syntax. Supply the ID and Preexec label of the single action this occurrence lowers to. The adapter admits only Core C11 `load`, `store`, and `fence` nodes. Admission is a syntax check, not a check of operands or memory order legality. For correspondence to the pinned backend, the caller must ensure its operand typing/normalization and symbolic translation premises hold (e.g. its single-sort load restriction). Neither a guard nor polarity is supplied: the leaf starts enabled, and polarity comes from `PolarizedAction`.
- **Conditions:** `Facts.condition` receives the path and the actual Core pure predicate. Supply its post-SSA Boolean value as a function of the valuation. The else guard is computed as its negation. The adapter does not interpret pure expressions, validate bindings, or establish that the valuation satisfies upstream equations.
- **Dependencies:** explicit `DependencyCandidates` use the same action IDs. As before, candidates are filtered by the generator; this pass does not infer taint or generate initial/global/parameter actions.

Admitted expression shapes are `pure`, the actions above, `if_`, `wseq`, `sseq`, `par [l, r]`, `let_`, and `bound`. `pure` emits nothing; `let_` and `bound` preserve their body's action/order contribution and do not evaluate the binding or return value. The traversal rejects missing lookups, all other expression/action shapes (including residual calls and compare-exchange), and non-binary `par`, even in inactive branches. `lowerPreexec` also rejects duplicate action IDs, including duplicates across mutually exclusive arms.

## Source rules

The upstream pin is [`rems-project/cerberus@b3e11ea334e95359907d4abf9194f0e7fedc6c6a`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a). See [`Store0`/`Load0` operand premises](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1527-L1550), [intermediate action conversion](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4752-L4813), and [complementary `Eif` guards](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1829-L1835).

Every sequence computes its left drop guard by the restricted [`drop_cont_e` rules](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1997-L2056): false at pure/action/parallel nodes, guarded OR at conditionals, OR at sequences. The upstream rules for `let_`/`bound` forward to the child, so erasing these wrappers preserves the recurrence. `dropCont_false` proves the resulting guard is false at every valuation, for any lowered subtree. There is no caller-supplied drop map.

The [regression](../../../tests/cerberus/BmcCoreAdapter.lean) sends an actual `Core.Expr` through `lowerPreexec` and the CAT adapter. It checks both predicate valuations against the same raw candidates, verifies syntax polarity and weak sequencing, and exercises rejection paths.

```sh
lake build --no-cache --wfail +Silmaril.Cerberus.Bmc.CoreAdapter.Thms \
  +tests.cerberus.BmcCoreAdapter +tests.cerberus.BmcCorePreexec +tests.cerberus.BmcPreexecCat
bash scripts/check-layout.sh
```
