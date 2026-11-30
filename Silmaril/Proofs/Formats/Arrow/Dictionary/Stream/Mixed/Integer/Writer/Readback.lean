module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer.Internal
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer (RecordColumn indexWord)

theorem index_word_exact {indexType : DictionaryIndexType} {index : Int} (fits : Representable indexType index) :
    indexWord indexType.width index < 2 * Signed.signBit indexType.width ∧
      Signed.indexValue indexType.signed indexType.width (indexWord indexType.width index) = index := by
  obtain ⟨width, signed⟩ := indexType
  cases signed with
  | true => exact Signed.Writer.index_word_exact fits
  | false =>
    have bounds : 0 ≤ index ∧ index < Int.ofNat (2 * Signed.signBit width) := fits
    have word : indexWord width index = index.toNat := by simp [indexWord, Int.not_lt.mpr bounds.1]
    change indexWord width index < 2 * Signed.signBit width ∧ Int.ofNat (indexWord width index) = index
    rw [word]
    exact ⟨(Int.toNat_lt bounds.1).mpr bounds.2, Int.toNat_of_nonneg bounds.1⟩

theorem records_reference {columns : List FieldInput} {records : List (List RecordColumn)}
    {first : Nat} {batches : List Integer.Batch} (expanded : expandRecords columns records first = .ok batches) :
    referenceRecords columns records = some batches ∧
      batches.map (List.map Signed.Writer.ObservedColumn.indices?) = records.map (List.map RecordColumn.indices?) :=
  Signed.Writer.Internal.records_reference_with
    (physical := FieldInput.widthInput) (binding := FieldInput.binding)
    (expand := expandColumn) (refuseLayout := .shape Signed.Writer.Internal.layoutError)
    (fun _ _ _ _ _ decoded => Signed.Writer.Internal.column_reference_with decoded) expanded

theorem emit_roundtrip {limits : Integer.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases batches, bases.Perm input.bases ∧ bases.map Prod.fst = input.baseOrder ∧
      reference input = some batches ∧
      batches.map (List.map Signed.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      Integer.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩ := by
  cases checked : emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    obtain ⟨bases, batches, order, expanded, parsed⟩ := result.property
    obtain ⟨perm, ids⟩ := Stream.Many.Writer.Internal.checked_order order
    obtain ⟨typed, slots⟩ := records_reference expanded
    exact ⟨bases, batches, perm, ids, typed, slots, parsed⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer
