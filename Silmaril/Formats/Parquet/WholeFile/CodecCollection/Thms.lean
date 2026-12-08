module

public import Silmaril.Formats.Parquet.WholeFile.CodecCollection.Defs
public import Silmaril.Formats.Parquet.PageBody.Collection.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.CodecCollection

/-! The two-leaf PLAIN whole-file profile refines the codec-collection page
relation. Every page of every selected column chunk, in every row group of a
`valid` file, is a codec-0 page body under `HoldsWith t`, for every collection
`t` whose codec-0 relation contains the identity. This includes the default
`PageBody.table`, where it is the original `Holds`.

This is soundness of the existing profile with respect to the collection, not
an equivalence. The profile is codec-0 only and keeps its reader-based page
premises, so no new relation is defined and no coverage beyond codec 0 is
claimed. -/

public section

namespace Silmaril.Formats.Parquet.WholeFile

open Silmaril.Relational
open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.Int32ByteArrayGroup

/-- Both selected columns of a witnessed group have their pages under `t`. -/
theorem groupWire_pagesWith {t : Lossless.Table Lossless.Bytes Int} (admits : ∀ s, t.Decodes 0 s s)
    {int32 byteArray : Field} {checked : Checked int32 byteArray} {limits : Limits} {index : Nat}
    {rows : List Row} (wire : GroupWire checked limits index rows) :
    ∃ group, ColumnPagesWith t checked.snapshot checked.int32Binding.columnOrdinal limits.column.framing group ∧
      ColumnPagesWith t checked.snapshot checked.byteArrayBinding.columnOrdinal limits.column.framing group :=
  Proofs.Formats.Parquet.WholeFile.CodecCollection.groupWire_pagesWith admits wire

/-- Every `valid` file's pages, in every group and both columns, are under `t`. -/
theorem valid_pagesWith {t : Lossless.Table Lossless.Bytes Int} (admits : ∀ s, t.Decodes 0 s s)
    {bytes : Silmaril.Formats.Bytes} {observed : Scan.Observation String Value} (h : valid bytes observed) :
    ∃ (limits : Limits) (derivation : Derivation limits),
      derivation.bytes = bytes ∧ observation derivation.int32 derivation.byteArray derivation.groups = observed ∧
      ∀ index, index < derivation.checked.snapshot.groupCount → ∃ group,
        ColumnPagesWith t derivation.checked.snapshot derivation.checked.int32Binding.columnOrdinal
          limits.column.framing group ∧
        ColumnPagesWith t derivation.checked.snapshot derivation.checked.byteArrayBinding.columnOrdinal
          limits.column.framing group :=
  Proofs.Formats.Parquet.WholeFile.CodecCollection.valid_pagesWith admits h

/-- The default collection: every `valid` file's pages are under `PageBody.table`. -/
theorem valid_pagesWith_table {bytes : Silmaril.Formats.Bytes} {observed : Scan.Observation String Value}
    (h : valid bytes observed) :
    ∃ (limits : Limits) (derivation : Derivation limits),
      derivation.bytes = bytes ∧ observation derivation.int32 derivation.byteArray derivation.groups = observed ∧
      ∀ index, index < derivation.checked.snapshot.groupCount → ∃ group,
        ColumnPagesWith PageBody.table derivation.checked.snapshot derivation.checked.int32Binding.columnOrdinal
          limits.column.framing group ∧
        ColumnPagesWith PageBody.table derivation.checked.snapshot derivation.checked.byteArrayBinding.columnOrdinal
          limits.column.framing group :=
  valid_pagesWith PageBody.table_admits_identity h

end Silmaril.Formats.Parquet.WholeFile
