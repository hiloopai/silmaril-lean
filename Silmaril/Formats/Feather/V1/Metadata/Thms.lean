module

public import Silmaril.Formats.Feather.V1.Metadata.Defs
import Silmaril.Proofs.Formats.Feather.V1.Metadata
import Silmaril.Proofs.Formats.Feather.V1.FlatBuffersCongr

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

/-- Two framings of the same bytes agree on the metadata position and length,
and their metadata bytes have the same contents. (They may differ in how the
`KBytes` tree is built; the relations are stated for one fixed framing.) -/
theorem LegacyFraming.layout_unique {input : KBytes} (framing framing' : LegacyFraming input) :
    framing.metadataStart = framing'.metadataStart ∧
      framing.metadataLength = framing'.metadataLength ∧
      framing.metadataBytes.toList = framing'.metadataBytes.toList := by
  have length : framing.metadataLength = framing'.metadataLength :=
    framing.metadataLengthWord.symm.trans framing'.metadataLengthWord
  have start : framing.metadataStart = framing'.metadataStart := by
    have := framing.metadataBounds; have := framing'.metadataBounds; omega
  exact ⟨start, length, by rw [framing.metadataExact, framing'.metadataExact, start, length]⟩

/-- The metadata relation is determined by the input bytes alone: any two
framings of the same input give the same table. -/
theorem MetadataAt.unique_input {input : KBytes} {framing framing' : LegacyFraming input}
    {table table' : Table} (rel : MetadataAt framing table) (rel' : MetadataAt framing' table') :
    table = table' := by
  have same := Proofs.Formats.Feather.V1.FlatBuffersCongr.readTableMetadata_framing framing
    framing' (LegacyFraming.layout_unique framing framing').2.2
  have h := ((readTableMetadata_ok_iff framing table).mpr rel).symm.trans
    (same.trans ((readTableMetadata_ok_iff framing' table').mpr rel'))
  exact Except.ok.inj h

end Silmaril.Formats.Feather.V1.Metadata
