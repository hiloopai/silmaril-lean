# C4 RC11 execution-graph foundation

This milestone adds a finite execution-graph interface and one Cerberus scalar witness. The public Lean modules are [`Silmaril/Machine/MemoryModel/Axiomatic/Defs.lean`](../../../Silmaril/Machine/MemoryModel/Axiomatic/Defs.lean), [`Thms.lean`](../../../Silmaril/Machine/MemoryModel/Axiomatic/Thms.lean), [`Silmaril/Cerberus/MemoryModel/RC11/Defs.lean`](../../../Silmaril/Cerberus/MemoryModel/RC11/Defs.lean), and [`Thms.lean`](../../../Silmaril/Cerberus/MemoryModel/RC11/Thms.lean).

`Graph n` uses `Fin n` event IDs. `Event` carries thread, sequencing index, scalar location, value, memory order and an explicit initialization flag. `po`, `rf`, `co` and `fr` are oriented source-to-target Boolean relations. `Graph.wellFormed` is an executable witness check that validates event kinds and locations, exactly one value-matching rf source for each read, explicit unique initialization writes, strict transitive per-location co, and exact `fr = rf⁻¹ ; co`. `Graph.hb` is the exact `Relation.TransGen` of `po ∪ sw`. `Graph.noThinAir` and `Graph.coherent` are separate acyclicity predicates. `Graph.checkFaults` reports the named failures.

SC is represented by `Graph.SCOrder`. It is a strict total order extending `po` and `co`, with a latest-write condition for every rf edge. `Graph.sc` keeps this order separate from RC11. The theorem `Silmaril.Cerberus.MemoryModel.RC11.sb_not_sc` derives the contradiction for both-zero store buffering from that order. `sb_rc11` proves the same explicit witness is accepted by the RC11 fragment.

The Cerberus pin is commit `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`.

- [`runtime/bmc/rc11.cat`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/runtime/bmc/rc11.cat)
- [`backend/bmc/bmc_conc.ml`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml)

This is a scalar approximation and pedagogical witness layer. Its `hbBase` is `po ∪ sw`, while the pinned Cat defines `sb = po | I * (M \ I)`, so this graph is not an upstream `sb` evaluator. Its coherence check uses acyclicity of `hbLoc | fr | co`, while the pinned Cat uses the irreflexive `hb ; eco` condition. The pinned Cat additionally defines `rs`, `asw`, SC-fence relations, `eco`, atomicity, races/undefinedness, and full `psc`. Initialization is explicit and unique per touched location, and initialization events are excluded from program order. `MemoryOrder.consume` is conservatively represented by acquire. Follow-up work should validate generated `bmc_conc.ml` actions, add the remaining RC11 relations, then connect finite enumeration and SMT witnesses.

The targeted checks are:

```sh
lake build --wfail Silmaril.Machine.MemoryModel.Axiomatic.Thms \
  Silmaril.Cerberus.MemoryModel.RC11.Thms tests.cerberus.MemoryModelRC11
bash scripts/check-layout.sh
```
