# From supplied Preexec actions to an SMT witness and execution view

[`PreexecSmt.Metadata`](../../Silmaril/Cerberus/Bmc/PreexecSmt/Defs.lean) indexes the supplied concrete event metadata and directional location/value facts by the existing Preexec carrier. `Metadata.fixed` obtains activity from the supplied valuation and the five raw structural relations from `PreexecCat.toEnv`; the [witness-to-SMT seam](cerberus-bmc-witness-smt.md) supplies the selector and coherence-clock variables. Check `Metadata.checkPartition` before using the correspondence: it is exactly the initial-thread check in `ConcreteRC11.run`, independent of the choices. The script itself does not check that partition.

The [adapter theorems](../../Silmaril/Cerberus/Bmc/PreexecSmt/Thms.lean) show that for any choices and display flag, the fixed-input CAT environment differs from `ConcreteRC11.envForRC11` only in visibility, and that ordinary check results are exactly equal. `pinned_run_total` proves that the full pinned CAT AST resolves, including its diagnostic names, for every finite environment; it does not imply consistency or absence of UB. Under the partition check, `script_sat_iff` states that satisfiability is equivalent to some choices producing a **consistent** checked report from `ConcreteRC11.run`, regardless of its UB observations.

`extract_decoded` passes a decoded satisfying model to [`GenericExtraction.extract`](../../Silmaril/Cerberus/Bmc/GenericExtraction/Defs.lean) and proves that it returns an execution view. Extraction runs in Lean after decoding with the requested display setting. The SMT script does not compute UB, display masks, or projections to source IDs. The checked regression uses two supplied Preexec actions at original IDs 41 and 92 and proves that a satisfying model decodes to an execution view with the RF edge and a reported race.

No source realization, external solver equivalence, C input generation, or full Core correspondence is claimed. The supplied event kinds, value facts and location facts are not reconstructed or checked against source execution in this adapter. A separate [finite valuation union](cerberus-bmc-finite-valuations.md) quantifies over a supplied list of valuations using this same interface.

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.PreexecSmt.Tests \
  +Silmaril.Cerberus.Bmc.PreexecSmt.Audits +tests.cerberus.BmcCat \
  +tests.cerberus.BmcConcreteRC11 +tests.cerberus.BmcGenericExtraction \
  +Silmaril.Cerberus.Bmc.WitnessSmt.Tests
```
