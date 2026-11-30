module

public import Silmaril.Formats.Arrow.Dictionary.File.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Writer.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Delta.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File.Delta (Index Update UpdateSequence readIndex)
open Silmaril.Formats.Arrow.Dictionary.File.Delta.Writer

private theorem update_length {limits : File.Limits} {wire : KBytes} {field : Dictionary.Field}
    {delta : Bool} {update : Update limits wire field delta} {values : Stream.DictionaryValues}
    (decoded : update.Wire values) : values.length = update.block.message.metadata.rowCount := by
  obtain ⟨_, _, _, column, observed, valuesEq⟩ := decoded
  rw [valuesEq, List.length_map, observed.length]

private theorem delta_lengths {limits : File.Limits} {wire : KBytes} {field : Dictionary.Field}
    {updates : List (Update limits wire field true)} {values : List Stream.DictionaryValues}
    (decoded : UpdateSequence Update.Wire updates values) :
    values.map List.length = updates.map (·.block.message.metadata.rowCount) := by
  induction decoded with
  | nil => rfl
  | cons head _ ih => simp [update_length head, ih]

private theorem updates_exact {limits : File.Delta.Limits} {wire : KBytes} {input : Input} (index : Index limits wire)
    (dictionary : index.dictionary.toList = input.dictionary)
    (sizes : File.Delta.Writer.Internal.UpdateSizes index input) :
    index.base.Wire input.base ∧ UpdateSequence Update.Wire index.deltas input.deltas := by
  obtain ⟨_, _, base, additions, baseWire, deltaWire, concatenated⟩ := index.dictionary_exact
  have same : base :: additions = input.base :: input.deltas := by
    apply List.eq_iff_flatten_eq.mpr
    refine ⟨by simpa only [List.flatten_cons, Input.dictionary] using concatenated.symm.trans dictionary, ?_⟩
    rw [List.map_cons, update_length baseWire, delta_lengths deltaWire]
    exact sizes
  obtain ⟨baseEq, deltasEq⟩ := List.cons.inj same
  exact ⟨baseEq ▸ baseWire, deltasEq ▸ deltaWire⟩

theorem emit_roundtrip {limits : File.Delta.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ (index : Index limits wire) (batches : List Stream.Batch),
      readIndex limits wire = .ok index ∧
      index.footer.field = input.field ∧ index.dictionary.toList = input.dictionary ∧
      index.base.Wire input.base ∧ UpdateSequence Update.Wire index.deltas input.deltas ∧
      index.observe = ⟨batches, none⟩ ∧ batches.map (·.indices) = input.batches ∧
      (∀ batch ∈ batches, Stream.referenceExpand input.dictionary batch.indices = some batch.values) ∧
      (∀ n, index.readBatchAt n = .ok batches[n]?) := by
  cases checked : File.Delta.Writer.Internal.emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    obtain ⟨batches, index, expanded, read, field, dictionary, sizes, observation⟩ := result.property
    obtain ⟨indices, values⟩ := File.Writer.Internal.expandBatches_exact expanded
    obtain ⟨base, deltas⟩ := updates_exact index dictionary sizes
    refine ⟨index, batches, read, field, dictionary, base, deltas, observation, indices, values, fun n => ?_⟩
    have complete : index.observe.failure = none := by rw [observation]
    simpa only [observation] using index.observe_indexed.2 complete n

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Delta.Writer
