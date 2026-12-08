module

public import Silmaril.Formats.Feather.V1.Metadata.Defs
import Silmaril.Proofs.Formats.Feather.V1.Metadata

public section

/-! The V1 metadata parser succeeds exactly on the declarative relation. -/

namespace Silmaril.Formats.Feather.V1.Metadata

open Silmaril

theorem readPrimitiveArray_ok_iff (bytes : KBytes) (position : Nat) (array : PrimitiveArray) :
    readPrimitiveArray bytes position = .ok array ↔ PrimitiveArrayAt bytes position array :=
  Proofs.Formats.Feather.V1.Metadata.readPrimitiveArray_ok_iff bytes position array

theorem readColumn_ok_iff (bytes : KBytes) (position : Nat) (column : Column) :
    readColumn bytes position = .ok column ↔ ColumnAt bytes position column :=
  Proofs.Formats.Feather.V1.Metadata.readColumn_ok_iff bytes position column

theorem readColumns_ok_iff (bytes : KBytes) (first count : Nat) (columns : List Column) :
    readColumns bytes first 0 count = .ok columns ↔
      columns.length = count ∧ ColumnsAt bytes first columns := by
  rw [Proofs.Formats.Feather.V1.Metadata.readColumns_ok_iff]
  simp only [Nat.zero_add, ColumnsAt]

theorem readTableMetadata_ok_iff {input : KBytes} (framing : LegacyFraming input)
    (table : Table) :
    readTableMetadata framing = .ok table ↔ MetadataAt framing table :=
  Proofs.Formats.Feather.V1.Metadata.readTableMetadata_ok_iff framing table

/-- The framed metadata bytes determine the table. -/
theorem MetadataAt.unique {input : KBytes} {framing : LegacyFraming input} {table table' : Table}
    (rel : MetadataAt framing table) (rel' : MetadataAt framing table') : table = table' :=
  Except.ok.inj (((readTableMetadata_ok_iff framing table).mpr rel).symm.trans
    ((readTableMetadata_ok_iff framing table').mpr rel'))

end Silmaril.Formats.Feather.V1.Metadata
