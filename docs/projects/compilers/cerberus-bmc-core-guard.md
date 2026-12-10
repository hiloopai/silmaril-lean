# Cerberus BMC: checked Boolean predicate guards

[`CoreGuard.produce`](../../../Silmaril/Cerberus/Bmc/CoreGuard/Defs.lean) builds a valuation-indexed guard from a real `Core.Pexpr` in a small post-SSA Boolean fragment: `val true`, `val false`, a bound `sym`, Boolean `not`, and a pure `if_`. Every node must have the `BaseType.boolean` annotation. Both arms of a pure conditional are checked, even if one is never selected. A missing symbol, a non-Boolean annotation or literal, a pure `let_`, or any other constructor causes rejection.

`Bindings sym σ` supplies **already evaluated** Boolean bindings as `sym → Option (σ → Bool)`. Producers for actual Core `Sym` should key by `Sym.key`, as Core's environment does. `CoreGuard.facts` uses a binding environment per conditional occurrence and plugs the producer into the [checked Core adapter](cerberus-bmc-core-adapter.md). The caller still supplies action facts. The adapter derives the else guard by negation and reports `missingCondition` if guard production fails. Neither pass evaluates an effectful `let_` binding erased by the adapter, validates an SSA assignment, or recovers a binding from an initializer. In particular, a predicate that reads such a binding requires a supplied value, not merely the presence of a `let_` wrapper.

[`produce_sound`](../../../Silmaril/Cerberus/Bmc/CoreGuard/Thms.lean) connects the guard to the existing Core `Dynamics.evalUpdate` pure evaluator for `Codec.wireModel` and `Sym`. `Lowers` tracks the original predicate and the corresponding expression with only its base-type annotations erased to `Unit`, as required by `Dynamics.PE`; it does not erase expression constructors. There is a single sufficient evaluation-depth bound independent of valuation. At any valuation, if each supplied symbol resolves in the concrete Core environment to exactly the supplied Boolean value, the evaluator returns the Boolean denoted by the guard. The producer does not run this evaluator or need a fuel parameter.

The [standalone pure-let checker](cerberus-bmc-core-let.md) handles one named Boolean binding by applying this let-free checker in two scopes.

## Pinned counterpart

At [`rems-project/cerberus@b3e11ea334e95359907d4abf9194f0e7fedc6c6a`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a), [`BmcZ3.z3_pe`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1279-L1291) looks up symbols and translates literal values ([including Booleans](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_common.ml#L154-L166)), and translates [`PEnot`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1401-L1403) and [`PEif`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1431-L1435) with Boolean negation and ite. [`Eif`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1829-L1835) records the predicate and its negation. The separate [binding pass](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L2492-L2499) is not modeled here. The Lean theorem compares concrete Boolean evaluations, not the OCaml translation or SMT models; there is no dependency on SMT or lifetime checks.

The [regression](../../../tests/cerberus/BmcCoreGuard.lean) checks both valuations through guard production and the existing `Core.Expr`-to-Preexec adapter. It also checks wrong annotations and literal kinds, absent symbols, and an unsupported pure let in an unselected arm.

```sh
lake build --no-cache --wfail +Silmaril.Cerberus.Bmc.CoreGuard.Thms \
  +tests.cerberus.BmcCoreGuard +tests.cerberus.BmcCoreAdapter
bash scripts/check-layout.sh
```
