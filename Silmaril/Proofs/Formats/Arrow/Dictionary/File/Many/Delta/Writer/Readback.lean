module

public import Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Many.Delta.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File.Many.Delta
open Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Writer
open Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Writer.Internal
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Internal (expandBatch expandRecords expand_indices)

private theorem expanded_indices {bindings : Stream.Many.Internal.Bindings} {ordinal : Nat}
    {records : List Stream.Many.Writer.RecordIndices} {batches : List Stream.Many.Batch}
    (expanded : expandRecords bindings ordinal records = .ok batches) :
    batches.map (fun batch => batch.map (·.indices)) = records := by
  induction records generalizing ordinal batches with
  | nil => cases expanded; rfl
  | cons indices rest ih =>
    cases head : expandBatch ordinal bindings indices with
    | error cause => simp [expandRecords, head, Bind.bind, Except.bind] at expanded
    | ok batch =>
      cases tail : expandRecords bindings (ordinal + 1) rest with
      | error cause => simp [expandRecords, head, tail, Bind.bind, Except.bind] at expanded
      | ok suffix =>
        simp [expandRecords, head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at expanded
        subst batches
        simp [expand_indices head, ih tail]

theorem emit_roundtrip {limits : File.Many.Delta.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ (index : Index limits wire) (batches : List Stream.Many.Batch),
      readIndex limits wire = .ok index ∧ index.footer.fields = input.fields ∧
      index.events = input.baseEvents ++ input.appendEvents ∧ index.dictionaries = input.dictionaries ∧
      reference input = some batches ∧ batches.map (fun batch => batch.map (·.indices)) = input.records ∧
      index.observe = ⟨batches, none⟩ ∧ ∀ n, index.readBatchAt n = .ok batches[n]? := by
  cases checked : emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    obtain ⟨columns, batches, index, bindings, expanded, read, fields, events, observed⟩ := result.property
    have typed : reference input = some batches := by
      simpa [reference, bindings, Bind.bind, Option.bind] using
        (Stream.Many.Writer.Internal.records_reference expanded)
    have complete : index.observe.failure = none := by rw [observed]
    refine ⟨index, batches, read, fields, events, index.final.trans (congrArg replay events),
      typed, expanded_indices expanded, observed, fun n => ?_⟩
    simpa only [observed] using index.observe_indexed.2 complete n

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Many.Delta.Writer
