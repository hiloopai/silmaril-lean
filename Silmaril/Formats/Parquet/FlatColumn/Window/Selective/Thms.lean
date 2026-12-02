module

public import Silmaril.Formats.Parquet.FlatColumn.Window.Selective.Defs
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Window.Selective.Correctness

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Window.Selective

open Arrow.RowSlice (Window)

variable {snapshot : Snapshot.Checked} {selection : Selection} {α ε : Type}
variable {binding : Binding snapshot selection} {limits : FlatColumn.Limits} {policy : Policy}
variable {decode : DecodePage α ε} {group : Nat}

/-- The prepared extents partition the exact selected footer group, using
the original ordered frames from the same snapshot and framing limits. -/
theorem Prepared.source_frames (prepared : Prepared binding limits policy decode group) :
    ∃ original column chunk frames,
      snapshot.groupAt group = some original ∧
      original.columns[binding.columnOrdinal]? = some column ∧
      Page.columnSpan snapshot.footer.start column.metadata = some chunk ∧
      Page.readChunk limits.framing snapshot.bytes chunk = .ok frames ∧
      prepared.pages.map OffsetIndex.Entry.frame = frames ∧
      prepared.rowCount = original.numRows.toNat ∧
      OffsetIndex.Partition 0 prepared.rowCount prepared.pages :=
  Proofs.Formats.Parquet.FlatColumn.Window.Selective.source_frames prepared

/-- Repeat reads recover the exact ordered nullable slices of the successful
full read. Each callback ordinal comes from the original selected pieces. -/
theorem Prepared.read_exact (prepared : Prepared binding limits policy decode group)
    {budget : Limits} {windows : List Window} {output : List (Result α)}
    (read : prepared.read budget windows = .ok output) :
    ∃ slots, readColumn binding limits policy decode group = .ok slots ∧
      output = windows.map (fun window =>
        ⟨window.select slots, (pieces window 0 prepared.pages).map Piece.ordinal⟩) :=
  Proofs.Formats.Parquet.FlatColumn.Window.Selective.read_exact prepared read

/-- A full-reader error refuses preparation with its original cause. -/
theorem prepare_sourceError {cause : FlatColumn.Error ε}
    (failed : readColumn binding limits policy decode group = .error cause) :
    prepare binding limits policy decode group = .error (.source cause) :=
  Proofs.Formats.Parquet.FlatColumn.Window.Selective.prepare_sourceError failed

end Silmaril.Formats.Parquet.FlatColumn.Window.Selective
