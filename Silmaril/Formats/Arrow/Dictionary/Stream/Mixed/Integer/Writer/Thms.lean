module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer

open Signed.Writer (RecordColumn indexWord)

/-- A representable index fits the full wire word and decodes exactly at
the declared signedness, including unsigned words with a set high bit. -/
theorem index_word_exact {indexType : DictionaryIndexType} {index : Int} (fits : Representable indexType index) :
    indexWord indexType.width index < 2 * Signed.signBit indexType.width ∧
      Signed.indexValue indexType.signed indexType.width (indexWord indexType.width index) = index :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer.index_word_exact fits

theorem Internal.records_reference {columns : List FieldInput} {records : List (List RecordColumn)}
    {first : Nat} {batches : List Batch} (expanded : Internal.expandRecords columns records first = .ok batches) :
    referenceRecords columns records = some batches ∧
      batches.map (List.map Signed.Writer.ObservedColumn.indices?) = records.map (List.map RecordColumn.indices?) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer.records_reference expanded

/-- Public readback recovers the exact schema widths and signedness,
base order, original nullable index slots and typed batches through EOS. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases batches, bases.Perm input.bases ∧ bases.map Prod.fst = input.baseOrder ∧
      reference input = some batches ∧
      batches.map (List.map Signed.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      Integer.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer
