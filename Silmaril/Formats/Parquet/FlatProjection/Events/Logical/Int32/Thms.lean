module

public import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32.Defs
import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Thms
import Silmaril.Formats.Arrow.Events.Thms

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.Logical

open Silmaril.Relational
open Arrow.Dictionary.Stream.Mixed
open Snapshot.FlatInt32.Pruning (Query)

variable {Cause : Type} {schema : Schema}

private theorem predicate_at (query : Query) (row : Scan.Row schema Values.Events.Cell)
    (i : Fin schema.width) (column : query.column = i.val) :
    int32Predicate query schema row = (Internal.int32Row row i).map (query.comparison.test · query.value) := by
  have valid : query.column < schema.width := column.symm ▸ i.isLt
  rw [int32Predicate, Query.predicate, dite_eq_left valid]
  exact congrArg (fun j : Fin schema.width => (Internal.int32Row row j).map (query.comparison.test · query.value))
    (Fin.ext column)

/-- A present Int32 cell uses the existing signed comparison. -/
theorem int32Predicate_present (query : Query) (row : Scan.Row schema Values.Events.Cell)
    (i : Fin schema.width) (column : query.column = i.val) (kind : (schema.kind i).2 = .int32)
    (value : Int32) (present : row i = some (.int32 value)) :
    int32Predicate query schema row = some (query.comparison.test value query.value) := by
  rw [predicate_at query row i column]
  simp [Internal.int32Row, kind, present]

/-- Either physical route to logical null gives the same unknown result. -/
theorem int32Predicate_null (query : Query) (row : Scan.Row schema Values.Events.Cell)
    (i : Fin schema.width) (column : query.column = i.val) (missing : row i = none) :
    int32Predicate query schema row = none := by
  rw [predicate_at query row i column]
  simp [Internal.int32Row, missing]

/-- Filtering completed event batches then projecting agrees with stable row
selection then projection on the completed table. Opening and terminal
outcomes keep their original payloads. -/
theorem collect_scanInt32 (source : Stream Cause) (query : Query)
    (selection : (s : Schema) → Scan.Projection s) :
    (scanInt32 source query selection).collect = source.collect.map (fun observation =>
      let s := observation.table.schema
      let p := selection s
      ⟨⟨p.schema, p.project (Scan.select (int32Predicate query s) observation.table.rows)⟩,
        observation.termination⟩) :=
  Arrow.Events.EventStream.collect_scan source selection (int32Predicate query)

/-- A shared filter and projection preserve logical equivalence across record
or row-group boundaries. -/
theorem scanInt32_equivalent {left right : Stream Cause} (query : Query)
    (selection : (s : Schema) → Scan.Projection s)
    (same : Arrow.Events.EventStream.Equivalent left right) :
    Arrow.Events.EventStream.Equivalent (scanInt32 left query selection) (scanInt32 right query selection) :=
  same.scan selection (int32Predicate query)

/-- Once both readers agree on the complete expanded schema and rows, their
nullable Int32 queries agree even when the IPC stream used dictionary updates. -/
theorem replacement_parquet_scanInt32 {ipcLimits : Values.Replacement.Limits} {ipcInput : KBytes}
    {trace : Values.Replacement.Trace} {offset : Nat}
    (readback : Values.Replacement.read ipcLimits ipcInput = .ok trace)
    (eos : trace.termination = .eos offset) {parquetLimits : FlatProjection.Events.Limits}
    {parquetInput : Bytes} {ordinals : Array Nat}
    (agreement : collectRows (readParquet (Cause := Values.Replacement.Error) parquetLimits parquetInput ordinals) =
      .ok (List.ofFn (Values.Events.schema trace.fields).kind,
        (trace.events.filterMap Values.Events.replacementRecord).flatMap Values.Events.expandedRows, .eos))
    (query : Query) (selection : (s : Schema) → Scan.Projection s) :
    Arrow.Events.EventStream.Equivalent
      (scanInt32 (ofIpc (Values.Events.ofReplacement (Values.Replacement.read ipcLimits ipcInput))) query selection)
      (scanInt32 (readParquet parquetLimits parquetInput ordinals) query selection) := by
  apply scanInt32_equivalent query selection (equivalent_iff_collectRows.mpr ?_)
  rw [collect_replacement readback, eos]
  exact agreement.symm

end Silmaril.Formats.Parquet.FlatProjection.Events.Logical
