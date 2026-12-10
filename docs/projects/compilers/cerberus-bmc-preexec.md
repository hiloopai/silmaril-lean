# Cerberus BMC guarded pre-execution slice

This milestone models the input symbolic-action boundary of Cerberus's BMC driver. The public modules are [`Silmaril/Cerberus/Bmc/Preexec/Defs.lean`](../../../Silmaril/Cerberus/Bmc/Preexec/Defs.lean) and [`Thms.lean`](../../../Silmaril/Cerberus/Bmc/Preexec/Thms.lean), with regressions in [`tests/cerberus/BmcPreexec.lean`](../../../tests/cerberus/BmcPreexec.lean).

## Pinned source and anchors

The source pin is [`rems-project/cerberus@b3e11ea334e95359907d4abf9194f0e7fedc6c6a`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a).

- [`bmc_conc.ml` `bmc_action` and `preexec`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L18-L32)
- [`bmc_conc.ml` `guard_action` and `guard_preexec`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L175-L185)
- [`bmc_incremental.ml` `mk_preexec` partition and raw edges](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L5418-L5465)
- [`bmc_incremental.ml` memory-module selection](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4369-L4374)
- [`bmc_incremental.ml` guarded branch lowering](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4886-L4925)
- [`bmc_conc.ml` `find_rel` (compares endpoint IDs)](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L160-L163)
- [`bmc_conc.ml` `GenericModel.compute_executions`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2459-L2499), which uses `MemoryModelCommon.initialise` and its [`asserts_from_relation` helper](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L982-L999)
- [`bmc_conc.ml` `GenericModel.extract_execution`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2506-L2655), including [removal of initial endpoints](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2609-L2655)

## Contracts and limits

The upstream action guard is an opaque Z3 expression. Lean represents it as `Guard σ := σ → Bool` and takes a valuation of type `σ` as input. `guardAction` preserves the action ID, polarity and label while conjoining guards. `guardPreexec` maps ordinary actions and leaves `initialActions` alone. `guardPreexec_active_iff` characterizes activity from the original pre-execution: either a matching original initial action has a true guard, or the new guard is true and a matching original ordinary action has a true guard.

`Preexecution.rawEdges` selects one of the five caller-supplied lists by `RawPrimitive` (`po`, `asw`, `addr`, `data`, `ctrl`). For source correspondence, IDs must be unique across both action partitions (`idsUnique`), and each supplied edge must refer to those actions and represent the output of upstream relation construction. Lean does not enforce those input premises: `Active` is existential over list entries even for duplicate IDs, and a dangling edge can be raw but cannot be guarded. The port does not compute `mk_preexec`'s same-thread `po`, parent-thread `asw`, or dependency filtering to `po`.

`MemoryModelCommon.initialise` asserts raw relation membership and nonmembership over action pairs independently of guards. `guardedB` instead models the restriction of a supplied relation to active endpoints, not the raw assertions. `guardedB_iff` identifies this restriction with `Guarded` pointwise. Upstream extraction keeps guard-true entries from the action map, may hide `Memop` and `Kill`, evaluates relations on the resulting pairs, and removes initial endpoints from the reported relations. `diagnosticB` is only an intermediate visible restriction of a supplied list: its caller provides the visibility mask, and it does **not** automatically remove initial endpoints. `mem_diagnosticB_iff` identifies membership in that intermediate list with `Visible`. Regressions independently hide each endpoint of an otherwise active edge and verify that an initial-incident edge can remain visible.

This slice does not construct Core executions or SSA, derive actions or edges from C, build memory witnesses, evaluate CAT, encode SMT, call Z3, or extract solver models. It is not a port of the complete checker or its execution reports.

## Verification

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.Preexec.Thms +tests.cerberus.BmcPreexec
bash scripts/check-layout.sh
```
