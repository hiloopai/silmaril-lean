module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8 (Batch ObservedColumn)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem column_reference {field : FieldInput} {column : RecordColumn}
    {ordinal index : Nat} {observed : ObservedColumn}
    (success : expandColumn ordinal index (FieldInput.binding field) column = .ok observed) :
    referenceColumn field column = some observed ∧ originalPhysical observed = column.physical.observe := by
  cases field with
  | plain field =>
    obtain ⟨name, nullable, kind⟩ := field
    cases kind <;> cases column <;> first | contradiction | cases success; exact ⟨rfl, rfl⟩
  | dictionary field base =>
    cases column with
    | int32 | utf8 => contradiction
    | indices indices =>
      obtain ⟨values, checked, exactColumn⟩ := bind_ok success
      cases exactColumn
      have reference := Stream.expand_reference base indices 0
      cases expanded : Stream.Internal.expandFrom base.toArray indices 0 with
      | error cause => simp [expanded, Except.mapError] at checked
      | ok decoded =>
        simp [expanded, Except.mapError] at checked
        subst decoded
        simp [referenceColumn, ← reference, expanded, Except.toOption, originalPhysical,
          RecordColumn.physical, Silmaril.Formats.Arrow.Writer.ColumnValues.observe]

private theorem batch_reference {fields : List FieldInput} {record : List RecordColumn} {ordinal index : Nat}
    {batch : Batch}
    (success : expandBatch ordinal index (fields.map FieldInput.binding) record = .ok batch) :
    referenceBatch fields record = some batch ∧
      batch.map originalPhysical = record.map (Silmaril.Formats.Arrow.Writer.ColumnValues.observe ∘ RecordColumn.physical) := by
  induction fields generalizing record index batch with
  | nil =>
    cases record with
    | nil => cases success; exact ⟨rfl, rfl⟩
    | cons => contradiction
  | cons field fields ih =>
    cases record with
    | nil => contradiction
    | cons column columns =>
      obtain ⟨_, head, rest⟩ := bind_ok success
      obtain ⟨_, tail, exactBatch⟩ := bind_ok rest
      cases exactBatch
      obtain ⟨typed, original⟩ := column_reference head
      obtain ⟨typedRest, originalRest⟩ := ih tail
      simp [referenceBatch, typed, typedRest, original, originalRest, Bind.bind, Option.bind, Pure.pure]

private theorem records_reference {fields : List FieldInput} {records : List (List RecordColumn)}
    {ordinal : Nat} {batches : List Batch}
    (success : expandRecords (fields.map FieldInput.binding) ordinal records = .ok batches) :
    records.mapM (referenceBatch fields) = some batches ∧
      batches.map (List.map originalPhysical) =
        records.map (List.map (Silmaril.Formats.Arrow.Writer.ColumnValues.observe ∘ RecordColumn.physical)) := by
  induction records generalizing ordinal batches with
  | nil => cases success; exact ⟨rfl, rfl⟩
  | cons record records ih =>
    obtain ⟨_, head, rest⟩ := bind_ok success
    obtain ⟨_, tail, exactBatches⟩ := bind_ok rest
    cases exactBatches
    obtain ⟨typed, original⟩ := batch_reference head
    obtain ⟨typedRest, originalRest⟩ := ih tail
    simp [List.mapM_cons, typed, typedRest, original, originalRest, Bind.bind, Option.bind, Pure.pure]

theorem emit_roundtrip {limits : Stream.Mixed.Utf8.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases batches, bases.Perm input.bases ∧ bases.map Prod.fst = input.baseOrder ∧
      reference input = some batches ∧
      batches.map (List.map originalPhysical) =
        input.records.map (List.map (Silmaril.Formats.Arrow.Writer.ColumnValues.observe ∘ RecordColumn.physical)) ∧
      Stream.Mixed.Utf8.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩ := by
  cases checked : emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    obtain ⟨bases, batches, order, expanded, parsed⟩ := result.property
    obtain ⟨perm, ids⟩ := Stream.Many.Writer.Internal.checked_order order
    obtain ⟨typed, original⟩ := records_reference expanded
    exact ⟨bases, batches, perm, ids, typed, original, parsed⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer
