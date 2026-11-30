module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer

open Signed.Writer (RecordColumn)

theorem Internal.records_reference {columns : List FieldInput} {records : List (List RecordColumn)}
    {first : Nat} {batches : List Batch} (expanded : Internal.expandRecords columns records first = .ok batches) :
    referenceRecords columns records = some batches ∧
      batches.map (List.map ObservedColumn.indices?) = records.map (List.map RecordColumn.indices?) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.records_reference expanded

/-- Expansion from checked dictionary bindings retains optional index slots
and agrees with reference expansion for those same dictionaries. -/
theorem Internal.bound_records_reference {bindings : List Internal.Binding}
    {records : List (List RecordColumn)} {first : Nat} {batches : List Batch}
    (expanded : Signed.Writer.Internal.expandRecordsWith Internal.expandColumn
      (.shape Signed.Writer.Internal.layoutError) bindings records first = .ok batches) :
    records.mapM (Signed.Writer.referenceBatchWith Internal.referenceBinding bindings) = some batches ∧
      batches.map (List.map ObservedColumn.indices?) = records.map (List.map RecordColumn.indices?) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.bound_records_reference expanded

/-- The public reader recovers the schema, typed bases in caller order,
original index validity and values, and reference-expanded batches through EOS.
Retaining indices distinguishes a null index from a live index into a null cell. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases batches, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      reference input = some batches ∧
      batches.map (List.map ObservedColumn.indices?) = input.records.map (List.map RecordColumn.indices?) ∧
      Values.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer
