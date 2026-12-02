module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Readback
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.FileReader.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta

open Stream.Mixed.Values (Batch CellHasType TypedColumn)
open Stream.Mixed.Signed (Indices referenceCell)

theorem Index.footer_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    (input.slice index.span.start index.span.length).toList =
      (input.toList.drop index.span.start).take index.span.length ∧
    readMixedValueFileFooterWith limits.many.file.ipc limits.deltas
      (input.slice index.span.start index.span.length) = .ok index.footer :=
  ⟨index.span.bytes_exact, index.footerRead⟩

theorem Index.block_order {limits : Limits} {input : KBytes} (index : Index limits input) :
    List.Pairwise (fun earlier later : FileBlock => earlier.endOffset ≤ later.offset)
      ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map Prod.snd) :=
  index.layout.fits.block_order

/-- An ID's own dictionary-footer subsequence determines every slot. -/
theorem replay_lookup (events : List Update) (id : Int) :
    (replay events).lookup id = (events.filter (·.id == id)).foldl applyToId none :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.replay_lookup events id

theorem Index.final_lookup {limits : Limits} {input : KBytes} (index : Index limits input) (id : Int) :
    index.dictionaries.lookup id = (index.events.filter (·.id == id)).foldl applyToId none := by
  rw [index.final, replay_lookup]

/-- A full base followed by appends retains its value tag and concatenates
the original cells in the selected ID's footer order. -/
theorem fold_appends (base : TypedColumn) (updates : List Update)
    (onlyDeltas : ∀ update ∈ updates, update.delta = true) :
    updates.foldl applyToId (some base) =
      some { base with cells := base.cells ++ updates.flatMap (·.values.cells) } :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.fold_appends base updates onlyDeltas

/-- Each base or delta has the original descriptor, layout and buffers at
its dictionary footer ordinal. -/
theorem Index.update_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {event : Update} (selected : index.events[n]? = some event) :
    ∃ block, index.updates[n]? = some block ∧ index.footer.dictionaries[n]? = some block.descriptor ∧
      UpdateWire (Values.Internal.declarations index.footer.fields) block event :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.update_exact index selected

theorem replay_typed {kinds : List (Int × Arrow.FieldType)} {events : List Update} {id : Int}
    {values : TypedColumn} (found : (replay events).lookup id = some values)
    (typed : ∀ update ∈ events, kinds.lookup update.id = some update.values.kind ∧
      ∀ cell ∈ update.values.cells, CellHasType update.values.kind cell) :
    kinds.lookup id = some values.kind ∧ ∀ cell ∈ values.cells, CellHasType values.kind cell :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.replay_typed found typed

/-- Every final dictionary retains its schema value type across all appends. -/
theorem Index.final_typed {limits : Limits} {input : KBytes} (index : Index limits input)
    {id : Int} {values : TypedColumn} (found : index.dictionaries.lookup id = some values) :
    (Values.Internal.declarations index.footer.fields).lookup id = some values.kind ∧
      ∀ cell ∈ values.cells, CellHasType values.kind cell :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.final_typed index found

theorem Index.dictionary_declared {limits : Limits} {input : KBytes} (index : Index limits input)
    {field : Field} {kind : Arrow.FieldType} {indexType : DictionaryIndexType}
    (member : MixedValueField.dictionary field kind indexType ∈ index.footer.fields) :
    ∃ cells, index.dictionaries.lookup field.id = some (TypedColumn.mk kind cells) :=
  index.recordIndex.dictionary_declared member

/-- Selected records and their typed spans use the final dictionary footer
fold, even for dictionary blocks physically after the record. -/
theorem Index.readBatchAt_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.recordIndex.records[n]? = some record ∧ index.footer.records[n]? = some record.descriptor ∧
      Stream.MessageWire (Many.narrow limits.many index.footer.fields.length) input record.descriptor.offset
        (record.descriptor.metadataLength - 8) record.block.message ∧
      record.block.message.bodyLength = record.descriptor.bodyLength ∧ record.block.message.kind = .record ∧
      Stream.Mixed.Values.RecordWire input (record.descriptor.offset + record.descriptor.metadataLength)
        index.footer.fields (replay index.events) record.block.message batch :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.readBatchAt_exact index read

/-- A selected slot keeps its own validity and uses the final dictionary
for expansion. A null index and a live reference to a null cell both
expand to null while remaining distinct in the original slots. -/
theorem Index.dictionary_slot {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position row : Nat} {batch : Batch} {field : Field} {kind : Arrow.FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn} {slot : Option Int}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values)) (slotAt : indices[row]? = some slot) :
    ∃ base, index.dictionaries.lookup field.id = some (TypedColumn.mk kind base) ∧ values.kind = kind ∧
      values.cells[row]? = referenceCell base slot ∧
      (slot = none → values.cells[row]? = some none) ∧
      (∀ i : Int, slot = some i → 0 ≤ i → base[i.toNat]? = some none → values.cells[row]? = some none) :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.dictionary_slot index read fieldAt columnAt slotAt

theorem Index.observe_indexed {limits : Limits} {input : KBytes} (index : Index limits input) :
    (∀ n, n < index.observe.batches.length → index.readBatchAt n = .ok index.observe.batches[n]?) ∧
    (index.observe.failure = none → ∀ n, index.readBatchAt n = .ok index.observe.batches[n]?) :=
  index.recordIndex.observe_indexed

theorem Index.observe_failure {limits : Limits} {input : KBytes} (index : Index limits input)
    {error : Values.BatchError} (failed : index.observe.failure = some error) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error error ∧
      ∃ descriptor, index.footer.records[n]? = some descriptor ∧ error.offset = descriptor.offset :=
  index.recordIndex.observe_failure failed

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta
