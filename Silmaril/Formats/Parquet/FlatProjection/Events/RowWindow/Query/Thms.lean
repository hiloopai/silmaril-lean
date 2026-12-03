module

public import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Defs
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Correctness

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query

open Silmaril.Relational
open Snapshot.FlatInt32.Pruning (Comparison)

variable {limits : Limits} {group : Nat}

/-- Opening the pair preserves the exact input bytes and original leaf ordinals. -/
theorem Pair.openFile_exact {limits : Events.Limits} {source : Bytes}
    {numberOrdinal textOrdinal : Nat} {pair : Pair}
    (bound : Pair.openFile limits source numberOrdinal textOrdinal = .ok pair) :
    pair.snapshot.bytes = source ∧ pair.number.columnOrdinal = numberOrdinal ∧
      pair.text.columnOrdinal = textOrdinal :=
  Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query.openFile_exact bound

/-- Successful admission witnessed the full ordinary read of this group. -/
theorem Prepared.full_read (prepared : Prepared limits group) :
    ∃ batch, prepared.pair.native.readGroup limits.reader group = .ok batch :=
  Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query.full_read prepared

/-- Normalize the common typed batches in their original order through EOS. -/
theorem Pair.normalize_collect (pair : Pair) (batches : List pair.Batch) :
    (pair.normalize batches).collect =
      .ok ⟨⟨pair.logical.schema, (batches.flatMap (·.toRows)).map pair.logical.row⟩, .eos⟩ :=
  Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query.normalize_collect pair batches

/-- An executed request may be assembled with other batches before the same scan. -/
theorem Prepared.execute_equivalent (prepared : Prepared limits group)
    {budget : FlatColumn.Window.Selective.Limits} {comparison : Comparison} {value : Int32}
    {selection : Selection} {request : Request prepared budget comparison value selection}
    {result : Execution prepared.pair} (ran : prepared.execute request = .ok result) :
    Arrow.Events.EventStream.Equivalent
      (Logical.scanInt32 (prepared.pair.normalize result.batches) ⟨0, comparison, value⟩ selection)
      (prepared.reference comparison value selection) :=
  Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query.execute_equivalent prepared ran

/-- An admitted query has the same ordered projected rows and EOS as the
ordinary checked mixed group, under its exact snapshot and reader policy. -/
theorem Prepared.run_equivalent (prepared : Prepared limits group)
    {budget : FlatColumn.Window.Selective.Limits} {comparison : Comparison}
    {value : Int32} {selection : Selection} {result : Result}
    (ran : prepared.run budget comparison value selection = .ok result) :
    Arrow.Events.EventStream.Equivalent result.stream (prepared.reference comparison value selection) :=
  Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query.run_equivalent prepared ran

end Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query
