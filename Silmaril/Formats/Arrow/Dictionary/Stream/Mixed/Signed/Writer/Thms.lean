module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer

/-- A representable signed index fits its complete wire word and decodes
back to the same mathematical integer. -/
theorem index_word_exact {width : IndexWidth} {index : Int} (fits : Representable width index) :
    indexWord width index < 2 * signBit width ∧ signedWord width (indexWord width index) = index :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.index_word_exact fits

theorem Internal.records_reference {fields : List FieldInput} {records : List (List RecordColumn)}
    {first : Nat} {batches : List Batch} (checked : Internal.expandRecords fields records first = .ok batches) :
    records.mapM (referenceBatch fields) = some batches ∧
      batches.map (List.map ObservedColumn.indices?) = records.map (List.map RecordColumn.indices?) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.records_reference checked

theorem Internal.column_reference_with {ε : Type} {field : FieldInput} {values : RecordColumn}
    {check : Int → IndexWidth → Indices → Except ε Unit} {refuseIndex : Int → IndexError → ε} {refuseKind : ε}
    {observed : Signed.ObservedColumn}
    (success : Internal.expandColumnWith check refuseIndex refuseKind (Internal.FieldInput.binding field)
      values = .ok observed) :
    referenceColumn field values = some observed ∧ ObservedColumn.indices? observed = values.indices? :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.column_reference_with success

theorem Internal.records_reference_by {α β γ ε : Type}
    {reference : α → RecordColumn → Option γ} {binding : α → β} {slots : γ → Option Indices}
    {expand : Nat → Nat → β → RecordColumn → Except ε γ} {refuseLayout : ε}
    (columnReference : ∀ ordinal column field values observed,
      expand ordinal column (binding field) values = .ok observed →
      reference field values = some observed ∧ slots observed = values.indices?)
    {fields : List α} {records : List (List RecordColumn)} {first : Nat} {batches : List (List γ)}
    (success : Internal.expandRecordsWith expand refuseLayout (fields.map binding) records first = .ok batches) :
    records.mapM (referenceBatchWith reference fields) = some batches ∧
      batches.map (List.map slots) = records.map (List.map RecordColumn.indices?) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.records_reference_by columnReference success

theorem Internal.records_reference_with {α β ε : Type}
    {physical : α → FieldInput} {binding : α → β}
    {expand : Nat → Nat → β → RecordColumn → Except ε Signed.ObservedColumn} {refuseLayout : ε}
    (columnReference : ∀ ordinal column field values observed,
      expand ordinal column (binding field) values = .ok observed →
      referenceColumn (physical field) values = some observed ∧ ObservedColumn.indices? observed = values.indices?)
    {fields : List α} {records : List (List RecordColumn)} {first : Nat} {batches : List Batch}
    (success : Internal.expandRecordsWith expand refuseLayout (fields.map binding) records first = .ok batches) :
    records.mapM (referenceBatch (fields.map physical)) = some batches ∧
      batches.map (List.map ObservedColumn.indices?) = records.map (List.map RecordColumn.indices?) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.records_reference_with columnReference success

/-- Checked output recovers the supplied schema widths, ordered full
bases, original signed index slots and their exact typed batches through EOS. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases batches, bases.Perm input.bases ∧ bases.map Prod.fst = input.baseOrder ∧
      reference input = some batches ∧
      batches.map (List.map ObservedColumn.indices?) = input.records.map (List.map RecordColumn.indices?) ∧
      Signed.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer
