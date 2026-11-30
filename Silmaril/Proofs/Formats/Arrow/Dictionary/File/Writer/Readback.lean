module

public import Silmaril.Formats.Arrow.Dictionary.File.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File.Writer

theorem expandBatches_exact {dictionary : Stream.DictionaryValues} {ordinal : Nat}
    {inputs : List Stream.Indices} {batches : List Stream.Batch}
    (expanded : File.Writer.Internal.expandBatches dictionary.toArray ordinal inputs = .ok batches) :
    batches.map (·.indices) = inputs ∧
      ∀ batch ∈ batches, Stream.referenceExpand dictionary batch.indices = some batch.values := by
  induction inputs generalizing ordinal batches with
  | nil =>
    simp [File.Writer.Internal.expandBatches] at expanded
    subst batches
    simp
  | cons indices rest ih =>
    cases head : Stream.Internal.expandFrom dictionary.toArray indices 0 with
    | error cause =>
      simp [File.Writer.Internal.expandBatches, head, Except.mapError, Bind.bind, Except.bind] at expanded
    | ok values =>
      cases tail : File.Writer.Internal.expandBatches dictionary.toArray (ordinal + 1) rest with
      | error cause =>
        simp [File.Writer.Internal.expandBatches, head, tail, Except.mapError, Bind.bind, Except.bind] at expanded
      | ok suffix =>
        simp [File.Writer.Internal.expandBatches, head, tail, Except.mapError, Bind.bind, Except.bind,
          Pure.pure, Except.pure] at expanded
        subst batches
        obtain ⟨order, exactValues⟩ := ih tail
        refine ⟨by simp [order], ?_⟩
        intro batch member
        rcases List.mem_cons.mp member with same | later
        · subst batch
          simpa [head, Except.toOption] using (Stream.expand_reference dictionary indices 0).symm
        · exact exactValues batch later

theorem emit_roundtrip {limits : File.Limits} {input : Input} {wire : KBytes}
    (written : File.Writer.emit limits input = .ok wire) :
    ∃ (index : File.Index limits wire) (batches : List Stream.Batch),
      File.readIndex limits wire = .ok index ∧
      index.footer.field = input.field ∧ index.dictionary.toList = input.dictionary ∧
      index.observe = ⟨batches, none⟩ ∧ batches.map (·.indices) = input.batches ∧
      (∀ batch ∈ batches, Stream.referenceExpand input.dictionary batch.indices = some batch.values) ∧
      (∀ n, index.readBatchAt n = .ok batches[n]?) := by
  cases checked : File.Writer.Internal.emitChecked limits input with
  | error cause => simp [File.Writer.emit, checked, Except.map] at written
  | ok result =>
    simp [File.Writer.emit, checked, Except.map] at written
    subst wire
    obtain ⟨batches, index, expanded, read, field, dictionary, observation⟩ := result.property
    obtain ⟨indices, values⟩ := expandBatches_exact expanded
    refine ⟨index, batches, read, field, dictionary, observation, indices, values, fun n => ?_⟩
    have complete : index.observe.failure = none := by rw [observation]
    simpa only [observation] using index.observe_indexed.2 complete n

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Writer
