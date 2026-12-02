module

public import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Defs
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Correctness

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query

open Snapshot.FlatInt32.Pruning (Comparison)

variable {limits : Limits} {group : Nat}

/-- An admitted query has the same ordered projected rows and EOS as the
ordinary checked mixed group, under its exact snapshot and reader policy. -/
theorem Prepared.run_equivalent (prepared : Prepared limits group)
    {budget : FlatColumn.Window.Selective.Limits} {comparison : Comparison}
    {value : Int32} {selection : Selection} {result : Result}
    (ran : prepared.run budget comparison value selection = .ok result) :
    Arrow.Events.EventStream.Equivalent result.stream (prepared.reference comparison value selection) :=
  Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query.run_equivalent prepared ran

end Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query
