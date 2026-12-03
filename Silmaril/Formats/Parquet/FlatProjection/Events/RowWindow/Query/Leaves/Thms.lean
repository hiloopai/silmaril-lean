module

public import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves.Defs
import all Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves.Defs
import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Thms

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves

open Silmaril.Relational
open FlatColumn.Window
open Snapshot.FlatInt32.Pruning (Comparison)

/- The bridge deliberately takes a row-window witness. The witness is the
   checked per-leaf readback obligation, while the theorem itself compares
   the resulting logical scan with the ordinary full scan. -/
theorem scan_batches_equivalent {limits : Limits} (prepared : Prepared limits)
    {comparison : Comparison} {value : Int32} {selection : Selection}
    {batches full : List (Batch prepared.checked)}
    (full_trace : prepared.checked.trace limits.group.reader = ⟨full, .eos⟩)
    (rows :
      ((batches.map prepared.logical.batch).flatMap (·.toRows)).filter
          (fun row => (Logical.int32Predicate ⟨0, comparison, value⟩ prepared.logical.schema row).getD false) =
        ((full.map prepared.logical.batch).flatMap (·.toRows)).filter
          (fun row => (Logical.int32Predicate ⟨0, comparison, value⟩ prepared.logical.schema row).getD false)) :
    Arrow.Events.EventStream.Equivalent
      (Logical.scanInt32 (prepared.normalize batches) ⟨0, comparison, value⟩ selection)
      (prepared.reference comparison value selection) := by
  have normalized : Logical.bind prepared.checked.schema = .ok prepared.logical :=
    prepared.normalized
  have normalize_exact (source : List (Batch prepared.checked)) :
      prepared.normalize source = Logical.ofParquet
        (.ok ⟨prepared.checked.schema, ⟨source, .eos⟩⟩) := by
    simp [Prepared.normalize, Logical.ofParquet, normalized, Logical.mapTermination]
  rw [normalize_exact batches]
  simp [Prepared.reference, full_trace, Logical.ofParquet, normalized,
    Logical.mapTermination]
  unfold Arrow.Events.EventStream.Equivalent
  rw [Logical.collect_scanInt32, Logical.collect_scanInt32]
  simp only [Except.map]
  simp only [Arrow.Events.EventStream.collect, Arrow.Events.Trace.collect,
    Except.map, Scan.select, Scan.Projection.project]
  simp [Arrow.Events.Trace.rows, rows]

theorem run_equivalent_of_rows {limits : Limits} (prepared : Prepared limits)
    {budget : FlatColumn.Window.Selective.Limits}
    {comparison : Comparison} {value : Int32} {selection : Selection}
    {result : Result} {batches full : List (Batch prepared.checked)}
    (_ran : prepared.run budget comparison value selection = .ok result)
    (executor : result.stream =
      Logical.scanInt32 (prepared.normalize batches) ⟨0, comparison, value⟩ selection)
    (full_trace : prepared.checked.trace limits.group.reader = ⟨full, .eos⟩)
    (rows :
      ((batches.map prepared.logical.batch).flatMap (·.toRows)).filter
          (fun row => (Logical.int32Predicate ⟨0, comparison, value⟩ prepared.logical.schema row).getD false) =
        ((full.map prepared.logical.batch).flatMap (·.toRows)).filter
          (fun row => (Logical.int32Predicate ⟨0, comparison, value⟩ prepared.logical.schema row).getD false)) :
    Arrow.Events.EventStream.Equivalent result.stream
      (prepared.reference comparison value selection) := by
  rw [executor]
  exact scan_batches_equivalent prepared full_trace rows

end Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves
