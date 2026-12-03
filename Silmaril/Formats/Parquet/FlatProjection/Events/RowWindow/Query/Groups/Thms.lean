module

public import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.Defs
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.Correctness

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups

open Snapshot.FlatInt32.Pruning (Comparison)

variable {limits : Limits}

/-- The admitted ordered file query uses the exact bytes and selected leaf ordinals. -/
theorem prepare_snapshot {source : Bytes} {numberOrdinal textOrdinal : Nat} {prepared : Prepared limits}
    (admitted : prepare limits source numberOrdinal textOrdinal = .ok prepared) :
    prepared.pair.snapshot.bytes = source ∧ prepared.pair.number.columnOrdinal = numberOrdinal ∧
      prepared.pair.text.columnOrdinal = textOrdinal :=
  Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.prepare_snapshot admitted

/-- Every original selected group completed during preparation, through EOS. -/
theorem Prepared.full_trace (prepared : Prepared limits) :
    ∃ batches : List prepared.pair.Batch,
      prepared.pair.native.trace limits.group.reader = ⟨batches, .eos⟩ :=
  Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.full_trace prepared

/-- Successful selective execution gives the same ordered nullable projection
    and terminal outcome as the ordinary checked file scan. The visits keep
    footer ordinals and the whole-file run stays within both requested caps. -/
theorem Prepared.run_equivalent (prepared : Prepared limits) {budget : FlatColumn.Window.Selective.Limits}
    {comparison : Comparison} {value : Int32} {selection : Selection} {result : Result}
    (ran : prepared.run budget comparison value selection = .ok result) :
    Arrow.Events.EventStream.Equivalent result.stream (prepared.reference comparison value selection) ∧
      result.groups.map Visit.ordinal = prepared.pair.native.indices ∧
      result.work ≤ budget.maxWork ∧ result.windows ≤ budget.maxWindows ∧
      result.windows = (result.groups.map fun entry => entry.windows.length).sum :=
  Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.run_equivalent prepared ran

end Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups
