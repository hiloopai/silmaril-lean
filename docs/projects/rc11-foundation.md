# C4 RC11 execution-graph foundation

This milestone adds a finite execution-graph interface and one Cerberus scalar witness. The public Lean modules are [`Silmaril/Machine/MemoryModel/Axiomatic/Defs.lean`](../../Silmaril/Machine/MemoryModel/Axiomatic/Defs.lean), [`Thms.lean`](../../Silmaril/Machine/MemoryModel/Axiomatic/Thms.lean), [`Silmaril/Cerberus/MemoryModel/RC11/Defs.lean`](../../Silmaril/Cerberus/MemoryModel/RC11/Defs.lean), and [`Thms.lean`](../../Silmaril/Cerberus/MemoryModel/RC11/Thms.lean).

`Graph n` uses `Fin n` event IDs. `Event` carries thread, sequencing index, scalar location, value, memory order and an explicit initialization flag. `po`, `rf`, `co` and `fr` are oriented source-to-target Boolean relations. `Graph.wellFormed` is an executable witness check that validates event kinds and locations, one rf source for each read, and per-location co totality. `Graph.hb` is the exact `Relation.TransGen` of `po ∪ sw`. `Graph.noThinAir` and `Graph.coherent` are separate acyclicity predicates. `Graph.checkFaults` reports the named failures.

SC is represented by `Graph.SCOrder`. It is a strict total order extending `po` and `co`, with a latest-write condition for every rf edge. `Graph.sc` keeps this order separate from RC11. The theorem `Silmaril.Cerberus.MemoryModel.RC11.sb_not_sc` derives the contradiction for both-zero store buffering from that order. `sb_rc11` proves the same explicit witness is accepted by the RC11 fragment.

The Cerberus pin is commit `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`.

- [`runtime/bmc/rc11.cat`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/runtime/bmc/rc11.cat)
- [`backend/bmc/bmc_conc.ml`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml)

The port covers the scalar event and witness fragment emitted by `bmc_conc.ml`, including initial actions, action IDs, same-thread sequencing, rf, mo/co, fr and the RC11 `sb_rf` and coherence checks. It does not yet represent range overlap, unspecified values, guarded symbolic events, dependence, mixed-size accesses, fences, RMW atomicity, the Cat parser, Cerberus's institution, or the SMT/BMC driver. `MemoryOrder.consume` is conservatively represented by the acquire annotation in this scalar interface. Follow-up work should validate the adapter against generated `bmc_conc.ml` actions, add the remaining RC11 relations (`psc`, races and undefinedness), then connect finite enumeration and SMT witnesses.

The targeted checks are:

```sh
lake build --wfail Silmaril.Machine.MemoryModel.Axiomatic.Thms \
  Silmaril.Cerberus.MemoryModel.RC11.Thms tests.cerberus.MemoryModelRC11
bash scripts/check-layout.sh
```
