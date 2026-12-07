# Cerberus BMC: initialized global load / Kill provenance bridge

[`InitializedLifetime.checkPair_iff_eval`](../../Silmaril/Cerberus/Bmc/InitializedLifetime/Thms.lean) checks one evaluated pair of the pinned [`memop_vcs`][vcs] lifetime assertions. The head is the ordinary load admitted by [`BodyRead.Prepared`](../../Silmaril/Cerberus/Bmc/GlobalScalarInit/BodyRead/Defs.lean); the other event is a supplied Kill. The theorem reuses the [actual typed load operand evaluation](../../Silmaril/Cerberus/Bmc/GlobalScalarInit/BodyRead/Thms.lean) after matching the weak binder for the initialized global. For the supplied Kill symbol, it reads the same runtime binding as `evalUpdate`, accepting only the allocated-object constructor. This does not run either memory effect.

## Source boundary

In the pinned PNVI sort, [provenance is a pointer field][ptr]. For a load and Kill, [`provs_of_bmcaction` and `compare_provs`][provs] compare two singleton provenance lists. Their intersection is nonempty exactly when those integer fields agree. The numeric addresses can differ; equal numeric addresses with different provenance do not intersect. This is not `SameLoc`, full pointer equality, or a lookup in the live allocation table.

Supply the Kill's symbol and its evaluated environment, plus its action ID, both guards and **forward** `hb(load, kill)` from the same evaluated instance. The load ID comes from the admitted body load. For source correspondence, the caller must identify that load in `exec.actions` and the supplied Kill in the initializer's `kills` list, use unique source action IDs (so ID equality represents event equality), and match the two evaluated allocated-pointer projections to their upstream pointer fields. The checker does not create a Kill, discover membership in the upstream event carrier, determine guards, or compute happens-before. An equal-ID input exercises the source exclusion; it does not admit a load and Kill with duplicate source IDs.

The result is `none` when the symbol is absent or does not evaluate to a supported allocated pointer. Otherwise the VC passes exactly when an active, distinct load/Kill pair with no forward `hb` has **different** provenance. The check is a single positive VC, not a whole-execution judgment. The [`PtrValidForDeref` result binding][deref] uses a related predicate with a different head filter and assertion role; that binding, other memops, free-of-static-allocation VCs, allocator/lifetime correctness, and installed-Cerberus parity are outside this slice.

The existing [typed global-load regression](../../tests/cerberus/BmcGlobalScalarInit.lean) exercises differing-address/same-provenance and equal-address/different-provenance pairs, each guard, forward `hb`, equal-ID exclusion and unsupported operand lookups. No reader guard, result extraction, or SMT lane is changed.

```sh
lake build --no-cache --wfail +tests.cerberus.BmcGlobalScalarInit
bash scripts/check-layout.sh
```

[provs]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L106-L134
[ptr]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_sorts.ml#L566-L616
[vcs]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L1042-L1061
[deref]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L1018-L1039
