module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Lz4Raw.Reader.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Lz4Raw.Reader

/-! Soundness of the uncompressed/Snappy/ZSTD/LZ4_RAW reader. -/

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Lz4Raw

open Silmaril.Relational
open Silmaril.Formats.Parquet

/-- Each leaf chunk read is bound to its footer codec, extent, frames, page
checksum status and callback result, in the same footer group. LZ4_RAW pages
also carry the specified page-body relation. -/
theorem readBound_wire {snapshot : Snapshot.Checked} {limits : Limits} {index : Nat}
    {bound : Ordered.Bound snapshot} {slots : List (Option (Value bound.column.2))}
    (read : readBound limits index bound = .ok slots) :
    ∃ group, ColumnWire limits index group bound.column bound.binding slots :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Lz4Raw.readBound_wire read

theorem readGroup_wire {checked : Ordered.Checked} {limits : Limits} {index : Nat}
    {columns : Scan.Columns checked.schema Value}
    (read : readGroup checked limits index = .ok columns) :
    ∃ group, checked.snapshot.groupAt index = some group ∧
      columns.rowCount = group.numRows.toNat ∧
      ∀ i, ColumnWire limits index group (checked.schema.kind i) (checked.binding i)
        (columns.values i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Lz4Raw.readGroup_wire read

/-- Soundness: a successful read is admitted by the uncompressed/Snappy/ZSTD/LZ4_RAW point. -/
theorem readFile_valid {limits : Limits} {source : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (read : readFile limits source = .ok table) :
    valid source table :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Lz4Raw.readFile_valid read

end Silmaril.Formats.Parquet.WholeFile.Ordered.Lz4Raw
