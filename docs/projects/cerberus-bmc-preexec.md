# Cerberus BMC guarded pre-execution slice

This milestone models the input symbolic-action boundary of Cerberus's BMC driver. The public modules are [`Silmaril/Cerberus/Bmc/Preexec/Defs.lean`](../../Silmaril/Cerberus/Bmc/Preexec/Defs.lean) and [`Thms.lean`](../../Silmaril/Cerberus/Bmc/Preexec/Thms.lean), with regressions in [`tests/cerberus/BmcPreexec.lean`](../../tests/cerberus/BmcPreexec.lean).

## Pinned source and anchors

The source pin is [`rems-project/cerberus@b3e11ea334e95359907d4abf9194f0e7fedc6c6a`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a).

- [`bmc_conc.ml` `bmc_action` and `preexec`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L18-L32)
- [`bmc_conc.ml` `guard_action` and `guard_preexec`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L175-L185)
- [`bmc_incremental.ml` `mk_preexec` partition and raw edges](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L5418-L5465)
- [`bmc_incremental.ml` memory-module selection](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4369-L4374)
- [`bmc_incremental.ml` guarded branch lowering](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4886-L4925)
- [`bmc_conc.ml` `GenericModel.compute_executions`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L1511-L1570)

The upstream action guard is an opaque Z3 expression. This port parameterizes it as `Guard σ := σ → Bool`, where a supplied valuation `σ` is the only evaluation language. `guardAction` preserves the action ID, polarity and label while conjoining guards. `guardPreexec` maps ordinary actions and retains `initialActions`, matching the upstream helper.

`PreexecDoc` stores raw `po`, `asw`, `addr`, `data` and `ctrl` edge lists. `guardedB` applies the valuation to both endpoints before consulting a raw edge. `diagnosticB` then applies a supplied visibility mask. The theorem `guardedB_iff` proves equivalence to the independently stated `Active`, `Raw` and `Guarded` relations pointwise. The tests cover toggled branches, nested conjunctions, initial-action retention, stable IDs, inactive edges and visible diagnostic extraction.

The slice does not construct Core executions or SSA, derive action lists from C, compute source dependencies, build memory witnesses, evaluate CAT, encode SMT, call Z3, or extract solver models. Raw edges are supplied input. The `po` and dependency fields are structural records for the next adapter boundary. `asw` is retained as a named raw relation because upstream `mk_preexec` constructs it separately.

## Verification

```sh
lake build --wfail Silmaril.Cerberus.Bmc.Preexec.Thms tests.cerberus.BmcPreexec
bash scripts/check-layout.sh
```
