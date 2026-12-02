module

public import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Defs
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Correctness
import Silmaril.Formats.Arrow.RowSlice.Thms

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow

open Silmaril.Relational
open Arrow.RowSlice (Window sliceBatch rows_sliceBatch)
open Snapshot.FlatInt32.Pruning (Comparison)

/-- Clipping at independent page cuts and concatenating returns exactly the
requested interval of the original column, provided the cuts cover its slots. -/
theorem assemble_exact {α : Type} (window : Window) (slots : List α) (cuts : List Nat)
    (coverage : cuts.sum = slots.length) : assemble window slots cuts = window.select slots :=
  Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.assemble_exact window slots cuts coverage

/-- The assembly has the typed schema and ordered batches of the same
reference slices after a successful complete group read. -/
theorem readWindows_exact {checked : Events.Checked} {limits : Limits} {group : Nat} {windows : List Window}
    {batches : List (Scan.Columns checked.schema Cell)}
    (opened : readWindows checked limits group windows = .ok batches) :
    ∃ batch, checked.readGroup limits.reader group = .ok batch ∧
      batches = windows.map (fun window => sliceBatch window batch) :=
  Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.readWindows_exact opened

/-- Completed rows from the admitted retained windows equal the same
half-open slices of the full mixed reader's ordered rows. The shared
nullable scan and projection can therefore consume either batch sequence. -/
theorem readRetained_rows_exact {checked : Events.Checked} {limits : Limits} {group : Nat}
    {name : String} {layout : FlatColumn.Layout}
    {binding : FlatColumn.Binding checked.snapshot ⟨name, .int32, layout⟩}
    {predicateLimits : ColumnIndex.Signed.Limits}
    {predicate : ColumnIndex.Signed.Pruning.Checked predicateLimits binding group}
    {comparison : Comparison} {value : Int32} {batches : List (Scan.Columns checked.schema Cell)}
    (opened : readRetained checked limits predicate comparison value = .ok batches) :
    ∃ batch, checked.readGroup limits.reader group = .ok batch ∧
      batches.flatMap (·.toRows) =
        (retainedWindows predicate comparison value).flatMap (fun window => window.select batch.toRows) := by
  obtain ⟨batch, full, rfl⟩ := readWindows_exact opened
  refine ⟨batch, full, ?_⟩
  simpa only [List.flatMap_map] using congrArg (retainedWindows predicate comparison value).flatMap
    (funext fun window => rows_sliceBatch window batch)

/-- After the shape caps admit the request, an original reader failure
arrives with its full original payload before any window can hide it. -/
theorem readWindows_sourceError {checked : Events.Checked} {limits : Limits} {group : Nat} {windows : List Window}
    {cause : Events.Error} (width : checked.width ≤ limits.reader.primitive.maxFields)
    (count : windows.length ≤ limits.maxWindows)
    (failed : checked.readGroup limits.reader group = .error cause) :
    readWindows checked limits group windows = .error (.source cause) :=
  Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.readWindows_sourceError width count failed

end Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow
