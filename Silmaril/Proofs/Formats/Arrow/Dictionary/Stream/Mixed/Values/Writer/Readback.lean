module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Internal
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer (RecordColumn)

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem map_error_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem column_reference {ordinal column : Nat} {field : FieldInput} {values : RecordColumn}
    {observed : Values.ObservedColumn}
    (success : expandColumn ordinal column (FieldInput.binding field) values = .ok observed) :
    referenceColumn field values = some observed ∧
      Stream.Mixed.Values.Writer.ObservedColumn.indices? observed = values.indices? := by
  cases field with
  | plain field =>
    obtain ⟨name, nullable, kind⟩ := field
    cases kind <;> cases values <;> first | contradiction | cases success; exact ⟨rfl, rfl⟩
  | dictionary field kind index base =>
    cases values with
    | int32 | utf8 => contradiction
    | indices indices =>
      obtain ⟨_, _, success⟩ := bind_ok success
      obtain ⟨values, expanded, exactColumn⟩ := bind_ok success
      cases exactColumn
      have reference := (Signed.expand_reference base.observe indices 0).symm
      rw [map_error_ok expanded] at reference
      exact ⟨by simp [referenceColumn, reference, Except.toOption], rfl⟩

theorem records_reference {columns : List FieldInput} {records : List (List RecordColumn)}
    {first : Nat} {batches : List Values.Batch} (expanded : expandRecords columns records first = .ok batches) :
    referenceRecords columns records = some batches ∧
      batches.map (List.map Stream.Mixed.Values.Writer.ObservedColumn.indices?) =
        records.map (List.map RecordColumn.indices?) :=
  Signed.Writer.Internal.records_reference_by
    (expand := expandColumn) (binding := FieldInput.binding) (refuseLayout := .shape Signed.Writer.Internal.layoutError)
    (fun _ _ _ _ _ decoded => column_reference decoded) expanded

theorem emit_roundtrip {limits : Values.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases batches, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      reference input = some batches ∧
      batches.map (List.map Stream.Mixed.Values.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      Values.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩ := by
  cases checked : emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    obtain ⟨bases, batches, order, expanded, parsed⟩ := result.property
    obtain ⟨perm, ids⟩ := Stream.Many.Writer.Internal.checked_order order
    obtain ⟨typed, slots⟩ := records_reference expanded
    have observedIds : (bases.map observeBase).map Prod.fst = input.baseOrder := by
      rw [List.map_map]
      exact ids
    exact ⟨bases.map observeBase, batches, perm.map observeBase, observedIds, typed, slots, parsed⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer
