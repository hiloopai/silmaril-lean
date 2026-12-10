# Cerberus BMC: finite completion of the common SC clock

[`SCClock.exists_iff`](../../../Silmaril/Cerberus/Bmc/SCClock/Thms.lean) isolates [`well_formed_sc_clk`][assert] in `MemoryModelCommon.initialise` at `rems-project/cerberus@b3e11ea334e95359907d4abf9194f0e7fedc6c6a`. The assertion ranges over all pairs from the filter `get_memorder a = C_mem_order Seq_cst`, including actions in either initial or ordinary partition. A pair with both guards true and distinct event identities must have distinct clocks. The [metadata dispatch][order] includes C SC fences as well as loads, stores and RMWs; Kill and Memop are NA. Clocks are [mathematical integers][decl]. No initial-clock convention from `co_init` is imposed here.

Match each finite vertex to a unique source action ID in the full `initial_actions @ actions` carrier. Supply that action's C metadata and evaluated guard; there is no visibility test. `keep` says which input clock values must be preserved. The theorem states that an assignment satisfying the pair constraints and retaining the input values on pinned or ineligible vertices exists **iff** the input values on pinned, active C SC vertices are pairwise distinct. `complete` keeps those values and assigns each remaining active SC vertex a distinct value above the maximum of zero and all input clocks (using its finite index). The otherwise-free case takes `keep` constantly false and needs no distinctness premise. This assumes no ordering or other constraints on the clocks being assigned.

The source [raw `sc_clk` CAT relation][raw] compares integer clocks at SC endpoints without a guard test; completion does not promise to preserve that relation. The pinned generic RC11 `psc` acyclicity check instead uses a [separate constraint clock][acyclic], and the existing [ConcreteRC11 adapter](cerberus-bmc-concrete-rc11.md) does not expose `scClk` for that CAT file. Other models may consume raw clock order, so the completion theorem does not extend to those constraints or claim solver equivalence. This also does not change the existing witness, CAT, or Core generation lanes.

Existing initialized-pointer and typed-branch pointer support carry provenance fields, not the common initializer's evaluated [provenance-intersection/dereference/lifetime/free assertions][lifetime]. Those obligations are outside this patch.

```sh
lake build --no-cache --wfail +tests.cerberus.BmcSCClock +tests.cerberus.BmcSameLoc \
  +tests.cerberus.BmcBaseWitness +tests.cerberus.BmcConcreteRC11
bash scripts/check-layout.sh
```

[assert]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L970-L980
[order]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_types.ml#L127-L137
[decl]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L585-L597
[raw]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L685-L691
[acyclic]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2417-L2429
[lifetime]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L1017-L1074
