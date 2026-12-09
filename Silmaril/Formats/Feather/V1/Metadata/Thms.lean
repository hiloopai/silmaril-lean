module

public import Silmaril.Formats.Feather.V1.Metadata.Defs
public import Silmaril.Prelude.Bytes.Equiv.Thms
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

/-- The metadata reader is invariant under content-equivalent metadata bytes,
even when the full-file KBytes trees differ. -/
theorem readTableMetadata_content {input input' : KBytes}
    (framing : LegacyFraming input) (framing' : LegacyFraming input')
    (same : framing.metadataBytes ≈ framing'.metadataBytes) :
    readTableMetadata framing = readTableMetadata framing' :=
  Proofs.Formats.Feather.V1.FlatBuffersCongr.readTableMetadata_content framing framing' same

/-- Metadata witnesses determine the same logical table across distinct
well-formed KBytes trees whenever their framed metadata bytes are content-equivalent. -/
theorem MetadataAt.unique_content {input input' : KBytes}
    {framing : LegacyFraming input} {framing' : LegacyFraming input'}
    {table table' : Table}
    (rel : MetadataAt framing table) (rel' : MetadataAt framing' table')
    (same : framing.metadataBytes ≈ framing'.metadataBytes) :
    table = table' := by
  exact Except.ok.inj (((readTableMetadata_ok_iff framing table).mpr rel).symm.trans
    ((readTableMetadata_content framing framing' same).trans
      ((readTableMetadata_ok_iff framing' table').mpr rel')))

/-- The framed metadata bytes determine the table. -/
theorem MetadataAt.unique {input : KBytes} {framing : LegacyFraming input} {table table' : Table}
    (rel : MetadataAt framing table) (rel' : MetadataAt framing table') : table = table' :=
  Except.ok.inj (((readTableMetadata_ok_iff framing table).mpr rel).symm.trans
    ((readTableMetadata_ok_iff framing table').mpr rel'))

/-- A framed input can be re-framed on any well-formed KBytes tree with the same
content. The metadata span and all header/footer checks are transported through
`KBytes` content congruence. -/
def LegacyFraming.congr_of_equiv {input input' : KBytes}
    (inputWf : input.wf = true) (input'Wf : input'.wf = true) (content : input ≈ input')
    (framing : LegacyFraming input) : LegacyFraming input' := by
  have length : input.len = input'.len := KBytes.len_eq_of_equiv inputWf input'Wf content
  have minimumSize := framing.minimumSize
  have metadataBounds := framing.metadataBounds
  have sliceRange : framing.metadataStart + framing.metadataLength ≤ input'.len := by
    rw [← length]
    omega
  have readHeaderRange : 0 + 4 ≤ input.len := by omega
  have readFooterRange : input'.len - 4 + 4 ≤ input.len := by
    rw [← length]
    omega
  have readLengthRange : input'.len - 8 + 4 ≤ input.len := by
    rw [← length]
    omega
  have lengthWord : input'.read (input'.len - 8) 4 = framing.metadataLength := by
    calc
      input'.read (input'.len - 8) 4 = input.read (input'.len - 8) 4 :=
        (KBytes.read_congr inputWf input'Wf content readLengthRange).symm
      _ = input.read (input.len - 8) 4 := by rw [length]
      _ = framing.metadataLength := framing.metadataLengthWord
  have header : input'.read 0 4 = magic := by
    rw [← framing.header]
    exact (KBytes.read_congr inputWf input'Wf content readHeaderRange).symm
  have footer : input'.read (input'.len - 4) 4 = magic := by
    calc
      input'.read (input'.len - 4) 4 = input.read (input'.len - 4) 4 :=
        (KBytes.read_congr inputWf input'Wf content readFooterRange).symm
      _ = input.read (input.len - 4) 4 := by rw [length]
      _ = magic := framing.footer
  exact {
    metadataStart := framing.metadataStart
    metadataLength := framing.metadataLength
    metadataBytes := input'.slice framing.metadataStart framing.metadataLength
    minimumSize := by rw [← length]; exact framing.minimumSize
    inputWf := input'Wf
    metadataPositive := framing.metadataPositive
    metadataStartBound := framing.metadataStartBound
    metadataBounds := by rw [← length]; exact framing.metadataBounds
    metadataDisjoint := by rw [← length]; exact framing.metadataDisjoint
    metadataWf := KBytes.wf_slice input' framing.metadataStart framing.metadataLength input'Wf sliceRange
    metadataExact := KBytes.toList_slice input' framing.metadataStart framing.metadataLength input'Wf sliceRange
    metadataLengthWord := lengthWord
    header := header
    footer := footer }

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
