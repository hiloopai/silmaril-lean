module

public import Silmaril.Formats.Arrow.Dictionary.File.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms
import Init.Data.List.Sort.Lemmas

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Delta

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File.Delta

private theorem update_wire {limits : File.Limits} {input : KBytes} {field : Dictionary.Field}
    {delta : Bool} {update : Update limits input field delta} {values : Stream.DictionaryValues}
    (wf : input.wf = true) (decoded : update.Decoded values) : update.Wire values := by
  obtain ⟨column, read, cells⟩ := decoded
  exact ⟨update.block.wire wf, update.block.bodyLength, update.kind,
    column, Stream.Internal.column_wire wf read, cells⟩

private theorem updates_wire {limits : File.Limits} {input : KBytes} {field : Dictionary.Field}
    {updates : List (Update limits input field true)} {additions : List Stream.DictionaryValues}
    (wf : input.wf = true) (decoded : UpdateSequence Update.Decoded updates additions) :
    UpdateSequence Update.Wire updates additions := by
  induction decoded with
  | nil => exact .nil
  | cons head _ ih => exact .cons (update_wire wf head) ih

theorem dictionary_exact {limits : File.Delta.Limits} {input : KBytes} (index : File.Delta.Index limits input) :
    ∃ baseValues additions, index.base.Wire baseValues ∧
      UpdateSequence Update.Wire index.deltas additions ∧
      index.dictionary.toList = baseValues ++ additions.flatten := by
  obtain ⟨baseValues, additions, base, deltas, appended⟩ := index.loaded
  exact ⟨baseValues, additions, update_wire index.span.source base,
    updates_wire index.span.source deltas, appended⟩

theorem layout_perm (footer : DeltaFileFooter) :
    ((physicalLayout footer).map Prod.snd).Perm (footer.base :: (footer.deltas ++ footer.records)) := by
  unfold physicalLayout
  refine ((List.merge_perm_append (le := _)).map Prod.snd).trans ?_
  refine (((List.mergeSort_perm _ _).append_right _).map Prod.snd).trans ?_
  rw [List.map_append, List.map_map, List.map_map]
  change (((footer.base :: footer.deltas).zipIdx.map Prod.fst) ++
    (footer.records.zipIdx.map Prod.fst)).Perm _
  simp [List.zipIdx_map_fst]

theorem readBatchAt_exact {limits : File.Delta.Limits} {input : KBytes} (index : File.Delta.Index limits input)
    {n : Nat} {batch : Stream.Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.recordIndex.records[n]? = some record ∧
      index.footer.records[n]? = some record.descriptor ∧
      record.block.message.kind = .record ∧
      Stream.MessageWire limits.file input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧
      (∃ column, Stream.ColumnWire input (record.descriptor.offset + record.descriptor.metadataLength)
        record.block.message (Stream.Internal.indexField index.footer.field) column ∧
          batch.indices = column.map Stream.int32?) ∧
      batch.indices.length = record.block.message.metadata.rowCount ∧
      ∃ baseValues additions, index.base.Wire baseValues ∧
        UpdateSequence Update.Wire index.deltas additions ∧
        Stream.referenceExpand (baseValues ++ additions.flatten) batch.indices = some batch.values := by
  obtain ⟨record, checked, desc, kind, frame, extent, column, rows, expanded⟩ :=
    index.recordIndex.readBatchAt_exact read
  obtain ⟨baseValues, additions, base, deltas, appended⟩ := dictionary_exact index
  exact ⟨record, checked, desc, kind, frame, extent, column, rows, baseValues, additions, base, deltas,
    by rw [← appended]; exact expanded⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Delta
