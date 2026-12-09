# Cerberus BMC: a concrete generic RC11 verdict

This pipeline checks a supplied finite candidate, then runs the existing [pinned RC11 CAT transcription](../../Silmaril/Cerberus/Bmc/Cat/RC11/Defs.lean). It is the `parse_from_model` / `GenericModel` path using [`runtime/bmc/rc11.cat`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/runtime/bmc/rc11.cat) at Cerberus `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`, not the separate OCaml `RC11MemoryModel`. See the [implementation](../../Silmaril/Cerberus/Bmc/ConcreteRC11/Defs.lean) and [boundary theorems](../../Silmaril/Cerberus/Bmc/ConcreteRC11/Thms.lean).

## One metadata record

`Candidate.event` describes the action form, C memory order (where present), and thread of each vertex. Thread tags distinguish the initial thread from all ordinary threads. The model checks agreement with the Preexec initial partition and takes action-ID uniqueness and correct raw structural edges as [input premises](cerberus-bmc-preexec-cat.md). The candidate's read/write kinds for the [base witness checker](cerberus-bmc-base-witness.md) are the same ones used for CAT; the caller does not supply two classifications.

The pinned [`baseset_to_filter`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2244-L2270) and [`bmc_types.ml` metadata helpers](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_types.ml#L127-L185) give the raw classifications. Loads and RMWs are reads; stores and RMWs are writes; `M` is their union. `A` means the action order differs from C `NA`, not that a supplied address is atomic. Kill and Memop default to `NA`, fence membership tests the constructor, and Consume is not classified as Acquire. Linux-only sets are empty on this C-order carrier.

The [generic raw-relation lookup](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2284-L2314) and [`mk_fn_apps`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L655-L733) give the relation cases. We keep the five Preexec structural relations, derive `rf` and `co` by the base witness definitions, and use supplied `sameLoc` for `loc`. `id` and converse `rfInv` use the existing CAT cases. `int`/`ext` test equality/inequality of thread tags, `rfi`/`rfe` restrict raw RF by those tests, and `poLoc` is `po ∩ loc`. These operations do not use guards or visibility. `atomicloc`, `nonatomicloc`, raw `scClk`, and `crit` are **not** populated: they are not referenced by this RC11 program, and the environment is not a general CAT input. In particular the RC11 `psc` acyclicity check is not a call to `scClk`; upstream [builds a separate clock for the constraint](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2404-L2429).

## Verdict and observations

The verdict distinguishes partition mismatch, base witness rejection, CAT inconsistency, a consistent candidate with reported UB, and acceptance by **these** checks. The underlying report retains CAT checks and observations even when CAT consistency fails; such observations are diagnostics, not a source execution. A CAT program error is propagated rather than classified as either acceptance or UB.

The program runs over the full vertex universe, with Preexec guards controlling activity. The observation view then restricts pairs to active, noninitial vertices and optionally hides Memop/Kill, following the [eligibility and UB stages of generic extraction](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2529-L2674). `projectEdges` translates finite observation pairs back to original IDs, without claiming source list ordering. This does not project the full source result (pre-execution, memory witness, address printing, return values, or solver blocking assertions). The [regressions](../../tests/cerberus/BmcConcreteRC11.lean) exercise acceptance, reported race, CAT inconsistency, witness rejection, and partition mismatch; they also show that an initial vertex can contribute to happens-before while remaining invisible in observations.

The location and loaded-value facts, read-from choices, coherence clocks, Preexec guards and structural relations are inputs. Source address and loaded-value equations, SC-clock distinctness outside the CAT constraint, memory-operation/critical-section assertions and VCs, and the generation and provenance of source facts are not validated here. This is not witness search, bounded Core generation, SMT, or a claim that a passing candidate is a full Cerberus model.

```sh
lake build --no-cache --wfail +Silmaril.Cerberus.Bmc.ConcreteRC11.Thms \
  +tests.cerberus.BmcConcreteRC11 +tests.cerberus.BmcBaseWitness +tests.cerberus.BmcCat
bash scripts/check-layout.sh
```
