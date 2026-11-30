module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Two.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Two.Writer

open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream (Limits)
open Silmaril.Formats.Arrow.Dictionary.Stream.Two (Fields Dictionaries Batch)
open Silmaril.Formats.Arrow.Dictionary.Stream.Two.Writer
open Silmaril.Formats.Arrow.Dictionary.Stream.Two.Writer.Internal

private theorem expand_batch_reference {bases : Dictionaries} {fields : Fields}
    {ordinal : Nat} {indices : RecordIndices} {batch : Batch}
    (expanded : expandBatch fields bases.1.toArray bases.2.toArray ordinal indices = .ok batch) :
    referenceBatch bases indices = some batch := by
  unfold referenceBatch
  rw [← Stream.expand_reference bases.1 indices.1 0, ← Stream.expand_reference bases.2 indices.2 0]
  cases left : Stream.Internal.expandFrom bases.1.toArray indices.1 0 with
  | error cause =>
    simp [expandBatch, left, Except.mapError, Bind.bind, Except.bind] at expanded
  | ok leftValues =>
    cases right : Stream.Internal.expandFrom bases.2.toArray indices.2 0 with
    | error cause =>
      simp [expandBatch, left, right, Except.mapError, Bind.bind, Except.bind] at expanded
    | ok rightValues =>
      simp [expandBatch, left, right, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
        at expanded
      simp [Except.toOption, Bind.bind, Option.bind, Pure.pure, expanded]

private theorem expand_records_reference {bases : Dictionaries} {fields : Fields}
    {records : List RecordIndices} {ordinal : Nat} {batches : List Batch}
    (expanded : expandRecords fields bases.1.toArray bases.2.toArray ordinal records = .ok batches) :
    reference bases records = some batches := by
  induction records generalizing ordinal batches with
  | nil => simpa [reference, expandRecords] using expanded
  | cons indices rest ih =>
    cases first : expandBatch fields bases.1.toArray bases.2.toArray ordinal indices with
    | error cause => simp [expandRecords, first, Bind.bind, Except.bind] at expanded
    | ok batch =>
      cases tail : expandRecords fields bases.1.toArray bases.2.toArray (ordinal + 1) rest with
      | error cause => simp [expandRecords, first, tail, Bind.bind, Except.bind] at expanded
      | ok suffix =>
        simp [expandRecords, first, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at expanded
        subst batches
        have head := expand_batch_reference (bases := bases) first
        have rest := ih tail
        unfold reference at rest
        simp [reference, List.mapM_cons, head, rest, Bind.bind, Option.bind, Pure.pure]

theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ batches, reference input.bases input.records = some batches ∧
      Stream.Two.read limits wire = .ok
        ⟨input.fields, (some input.bases.1, some input.bases.2), batches, .eos (wire.len - 8)⟩ := by
  cases checked : emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    obtain ⟨batches, expanded, readback⟩ := result.property
    exact ⟨batches, expand_records_reference expanded, readback⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Two.Writer
