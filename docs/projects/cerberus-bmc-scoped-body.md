# Cerberus BMC: scoped Core bodies to pre-execution

[`ScopedBody.lowerPreexec`](../../Silmaril/Cerberus/Bmc/ScopedBody/Defs.lean) is a separate checked entry point from typed `Core.Expr` to the existing Preexec generator. The [ordinary adapter](cerberus-bmc-core-adapter.md) is unchanged. The strict path takes an outer environment of already evaluated Boolean bindings and action leaf facts, but no caller-supplied condition table. It builds that table from the same Core body it then hands to the ordinary adapter.

## Checked fragment and environments

- An expression-body `let_` requires a named Boolean base pattern and a RHS accepted by the [let-free Boolean guard checker](cerberus-bmc-core-guard.md). Check the RHS in the parent environment, then insert the result at `Sym.key` for the child only. Nested expression-body lets are supported. Other let patterns or RHSs (including a pure let in the RHS) are rejected.
- An `if_` condition must pass the same checker in the environment at that occurrence. Both arms start in that environment and are checked, even if one is inactive. No bindings flow out of an arm. The adapter derives the else guard by negation.
- `wseq` and `sseq` require a wildcard base pattern (`none`); this matches any returned value without binding it. Neither left-subtree bindings nor the left result are passed to the right. Named and destructuring sequence patterns are rejected. This pass does not evaluate the left result or check that it returns.
- `bound` and binary `par` preserve the incoming environment for each child. A `pure` expression contributes no action and its value is not evaluated. Action eligibility, leaf lookup, order, dependencies and action ID validation are unchanged from the ordinary adapter. All other expression shapes are rejected.

[`Scoped`](../../Silmaril/Cerberus/Bmc/ScopedBody/Defs.lean) records the environment and guard premises at each node, with table paths following the adapter's occurrence numbering. [`lowerPreexec_sound`](../../Silmaril/Cerberus/Bmc/ScopedBody/Thms.lean) proves that successful generation uses this rule-derived table and the existing `CoreAdapter.Lowers` and `generate` rules. [`let_rhs_sound`](../../Silmaril/Cerberus/Bmc/ScopedBody/Thms.lean) connects each let premise to Core semantics for `Codec.wireModel` and `Sym`: at sufficient depth, in a concrete environment agreeing with the parent bindings at a valuation, the RHS evaluates to the produced Boolean; `matchPattern` yields its singleton binding; `extendEnv` yields agreement with the derived child environment. Therefore the same premise applies at the next nested let, and `CoreGuard.produce_sound` applies to conditions in that scope. This is a correspondence for RHSs, environments and checked source generation, not a theorem that executing the entire Core body produces the pre-execution.

## Pinned boundary and remaining gaps

At [Cerberus `b3e11ea3`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a), [SSA for `Elet`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L991-L995) processes the RHS, renames the pattern, then processes the child. The [binding pass](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L2492-L2510) emits an equation for `Elet` and guards the equations in `Eif` arms; [the action pass](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4891-L4904) then visits the child and guards the conditional actions. For this reading the caller supplies well-scoped post-SSA keys: each binder has a fresh key not occurring in its RHS and distinct from other definitions. The checker implements Core lexical shadowing on equal keys, not a validator of SSA freshness or those equations.

For [`Ewseq`/`Esseq`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L2513-L2521), the source equation uses the translated **effectful left expression's result**, not a pure RHS. The wildcard uses no such binding. Supporting any other pattern requires result lowering and a continuation premise; this path deliberately rejects it. Inlining, taint, validation of supplied leaf facts, initializer/prefix actions, SMT and lifetime checks remain outside this pass.

The [regression](../../tests/cerberus/BmcScopedBody.lean) runs a real Core body with nested branches and chained Boolean lets through pre-execution generation under both valuations. It checks raw order and activity, and detects binding leakage and unsupported patterns.

```sh
lake build --no-cache --wfail +Silmaril.Cerberus.Bmc.ScopedBody.Thms \
  +tests.cerberus.BmcScopedBody +tests.cerberus.BmcCoreLet +tests.cerberus.BmcCoreAdapter
bash scripts/check-layout.sh
```
