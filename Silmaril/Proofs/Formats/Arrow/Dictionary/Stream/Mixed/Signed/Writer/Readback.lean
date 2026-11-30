module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (Batch Indices IndexError ObservedColumn signBit signedWord)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.Internal

theorem index_word_exact {width : IndexWidth} {index : Int} (fits : Representable width index) :
    indexWord width index < 2 * signBit width ∧ signedWord width (indexWord width index) = index := by
  unfold Representable at fits
  unfold signedWord indexWord
  simp only [Int.ofNat_eq_natCast] at fits ⊢
  split
  · constructor
    · omega
    · split <;> omega
  · constructor
    · omega
    · split <;> omega

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

theorem column_reference_with {ε : Type} {field : FieldInput} {values : RecordColumn}
    {check : Int → IndexWidth → Indices → Except ε Unit} {refuseIndex : Int → IndexError → ε}
    {refuseKind : ε} {observed : ObservedColumn}
    (success : expandColumnWith check refuseIndex refuseKind (FieldInput.binding field) values = .ok observed) :
    referenceColumn field values = some observed ∧
      Stream.Mixed.Signed.Writer.ObservedColumn.indices? observed = values.indices? := by
  cases field with
  | plain field =>
    obtain ⟨name, nullable, kind⟩ := field
    cases kind <;> cases values <;> first | contradiction | cases success; exact ⟨rfl, rfl⟩
  | dictionary field width base =>
    cases values with
    | int32 | utf8 => contradiction
    | indices indices =>
      obtain ⟨_, _, success⟩ := bind_ok success
      obtain ⟨values, expanded, exactColumn⟩ := bind_ok success
      cases exactColumn
      have checked := mapError_ok expanded
      have reference := (Stream.Mixed.Signed.expand_reference base indices 0).symm
      rw [checked] at reference
      exact ⟨by simp [referenceColumn, reference, Except.toOption], rfl⟩

private theorem batch_reference_with {α β γ ε : Type}
    {reference : α → RecordColumn → Option γ} {binding : α → β} {slots : γ → Option Indices}
    {expand : Nat → β → RecordColumn → Except ε γ} {refuseLayout : ε}
    (columnReference : ∀ column field values observed, expand column (binding field) values = .ok observed →
      reference field values = some observed ∧ slots observed = values.indices?)
    {fields : List α} {record : List RecordColumn} {column : Nat} {batch : List γ}
    (success : expandBatchWith expand refuseLayout column (fields.map binding) record = .ok batch) :
    referenceBatchWith reference fields record = some batch ∧
      batch.map slots = record.map RecordColumn.indices? := by
  induction fields generalizing record column batch with
  | nil =>
    cases record with
    | nil => cases success; exact ⟨rfl, rfl⟩
    | cons => contradiction
  | cons field fields ih =>
    cases record with
    | nil => contradiction
    | cons values rest =>
      obtain ⟨_, head, success⟩ := bind_ok success
      obtain ⟨_, tail, exactBatch⟩ := bind_ok success
      cases exactBatch
      obtain ⟨typed, original⟩ := columnReference _ field _ _ head
      obtain ⟨typedRest, originalRest⟩ := ih tail
      simp [referenceBatchWith, typed, typedRest, original, originalRest, Bind.bind, Option.bind, Pure.pure]

theorem records_reference_by {α β γ ε : Type}
    {reference : α → RecordColumn → Option γ} {binding : α → β} {slots : γ → Option Indices}
    {expand : Nat → Nat → β → RecordColumn → Except ε γ} {refuseLayout : ε}
    (columnReference : ∀ ordinal column field values observed,
      expand ordinal column (binding field) values = .ok observed →
      reference field values = some observed ∧ slots observed = values.indices?)
    {fields : List α} {records : List (List RecordColumn)} {first : Nat} {batches : List (List γ)}
    (success : expandRecordsWith expand refuseLayout (fields.map binding) records first = .ok batches) :
    records.mapM (referenceBatchWith reference fields) = some batches ∧
      batches.map (List.map slots) = records.map (List.map RecordColumn.indices?) := by
  unfold expandRecordsWith at success
  induction records generalizing first batches with
  | nil => cases success; exact ⟨rfl, rfl⟩
  | cons record records ih =>
    simp only [List.zipIdx_cons, List.mapM_cons] at success
    obtain ⟨_, head, success⟩ := bind_ok success
    obtain ⟨_, tail, exactBatches⟩ := bind_ok success
    cases exactBatches
    obtain ⟨typed, original⟩ := batch_reference_with (columnReference first) head
    obtain ⟨typedRest, originalRest⟩ := ih tail
    simp [List.mapM_cons, typed, typedRest, original, originalRest, Bind.bind, Option.bind, Pure.pure]

private theorem reference_batch_map {α : Type} (physical : α → FieldInput)
    (fields : List α) (record : List RecordColumn) :
    referenceBatch (fields.map physical) record =
      referenceBatchWith (referenceColumn ∘ physical) fields record := by
  induction fields generalizing record with
  | nil => cases record <;> rfl
  | cons field fields ih =>
    cases record with
    | nil => rfl
    | cons column rest =>
      simp only [List.map_cons, referenceBatch, referenceBatchWith, Function.comp_apply]
      rw [show referenceBatchWith referenceColumn (fields.map physical) rest = _ from ih rest]

theorem records_reference_with {α β ε : Type}
    {physical : α → FieldInput} {binding : α → β}
    {expand : Nat → Nat → β → RecordColumn → Except ε ObservedColumn} {refuseLayout : ε}
    (columnReference : ∀ ordinal column field values observed,
      expand ordinal column (binding field) values = .ok observed →
      referenceColumn (physical field) values = some observed ∧
        Stream.Mixed.Signed.Writer.ObservedColumn.indices? observed = values.indices?)
    {fields : List α} {records : List (List RecordColumn)} {first : Nat} {batches : List Batch}
    (success : expandRecordsWith expand refuseLayout (fields.map binding) records first = .ok batches) :
    records.mapM (referenceBatch (fields.map physical)) = some batches ∧
      batches.map (List.map Stream.Mixed.Signed.Writer.ObservedColumn.indices?) =
        records.map (List.map RecordColumn.indices?) := by
  rw [funext (reference_batch_map physical fields)]
  exact records_reference_by (reference := referenceColumn ∘ physical) columnReference success

theorem records_reference {fields : List FieldInput} {records : List (List RecordColumn)}
    {ordinal : Nat} {batches : List Batch}
    (success : expandRecords fields records ordinal = .ok batches) :
    records.mapM (referenceBatch fields) = some batches ∧
      batches.map (List.map Stream.Mixed.Signed.Writer.ObservedColumn.indices?) =
        records.map (List.map RecordColumn.indices?) := by
  have exactRead := records_reference_with (physical := id) (binding := FieldInput.binding)
    (expand := expandColumn) (refuseLayout := layoutError)
    (fun _ _ _ _ _ decoded => column_reference_with decoded) success
  simpa only [List.map_id] using exactRead

theorem emit_roundtrip {limits : Stream.Mixed.Signed.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases batches, bases.Perm input.bases ∧ bases.map Prod.fst = input.baseOrder ∧
      reference input = some batches ∧
      batches.map (List.map Stream.Mixed.Signed.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      Stream.Mixed.Signed.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩ := by
  cases checked : emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    obtain ⟨bases, batches, order, expanded, parsed⟩ := result.property
    obtain ⟨perm, ids⟩ := Stream.Many.Writer.Internal.checked_order order
    obtain ⟨typed, original⟩ := records_reference expanded
    exact ⟨bases, batches, perm, ids, typed, original, parsed⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer
