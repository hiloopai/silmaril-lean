module

public import Silmaril.Machine.ObsTrace.Defs

/-! # ObsTrace: shared finite/infinite observation carrier

Re-exports `ObsTrace`, `IsSilentlyDiverging`, `IsGenuinelyInfinite`, and their
basic theorems.

An `ObsTrace Event` is either a finite event list (`ObsTrace.finite`) or an
infinite stream of per-step event-batch lists (`ObsTrace.infinite`).

**Shared seam.** This type is the shared observation carrier used by:
* `Machine.BehSet` — `ObsBehSet Event = BehSet (ObsTrace Event)`,
* `Machine.InfTrace` — `InfRuns.toObsTrace` converts an infinite execution,
* UB-erasure analyses (a19d6a80).

**Silently-diverging vs genuinely-infinite.** `IsSilentlyDiverging` holds when
the stream is eventually all-empty; `IsGenuinelyInfinite` holds when non-empty
batches occur without bound. These predicates are mutually exclusive and cover
the full `ObsTrace.infinite` case.
-/
