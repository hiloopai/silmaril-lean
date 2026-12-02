module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Thms
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Delta

open _root_.Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Delta.Internal (codec)
open File.Mixed.Values.Lz4.Linked (BodyWire)
open File.Mixed.Values.Lz4.Linked.Internal (Allowance PlannedRecord)
open File.Mixed.Values.Delta (Update applyToId)
open File.Many (narrow)
open Stream.Mixed.Values (Batch CellHasType TypedColumn bufferIndex)
open Stream.Mixed.Values.Compressed.Internal (layoutFields)
open Stream.Mixed.Signed (Indices IndexCellWireWith referenceCell)
open BodyCompression.Lz4Frame.Multi (Expanded)

theorem Index.footer_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    (input.slice index.opened.span.start index.opened.span.length).toList =
      (input.toList.drop index.opened.span.start).take index.opened.span.length ∧
    readLz4MixedValueFileFooterWith limits.typed.many.file.ipc limits.typed.deltas
      (input.slice index.opened.span.start index.opened.span.length) = .ok index.footer :=
  ⟨index.opened.span.bytes_exact, index.opened.footerRead⟩

/-- The original opening message and footer agree on normalized fields and the compression feature. -/
theorem Index.schema_exact {limits : Limits} {input : KBytes} (index : Index limits input) :
    ∃ size, readEnvelope limits.typed.many.file.ipc input 8 = .ok (.metadata size) ∧
      (input.slice 16 size).toList = (input.toList.drop 16).take size ∧
      readMixedValueLz4Schema limits.typed.many.file.ipc
        (input.slice 16 size) = .ok (index.footer.compressedBody, index.footer.fields) :=
  Compressed.schema_exactUsing index.opened

theorem Index.block_order {limits : Limits} {input : KBytes} (index : Index limits input) :
    List.Pairwise (fun earlier later : FileBlock => earlier.endOffset ≤ later.offset)
      ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map Prod.snd) :=
  index.opened.layout.fits.block_order

/-- The selected ID's footer subsequence defines its final dictionary. -/
theorem Index.final_lookup {limits : Limits} {input : KBytes} (index : Index limits input) (id : Int) :
    index.dictionaries.lookup id = (index.events.filter (·.id == id)).foldl applyToId none :=
  Compressed.Delta.final_lookup index id

/-- The per-ID sequence of a full base and appends concatenates cells in footer order. -/
theorem Index.final_appended {limits : Limits} {input : KBytes} (index : Index limits input)
    {id : Int} {base : TypedColumn} {appends : List Update}
    (sequence : index.events.filter (·.id == id) = ⟨id, false, base⟩ :: appends)
    (onlyAppends : ∀ event ∈ appends, event.delta = true) :
    index.dictionaries.lookup id =
      some { base with cells := base.cells ++ appends.flatMap (·.values.cells) } := by
  rw [index.final_lookup id, sequence]
  exact Values.Delta.fold_appends base appends onlyAppends

/-- Each full base or append retains its original descriptor and checked logical value buffers. -/
theorem Index.update_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {event : Update} (selected : index.events[n]? = some event) :
    ∃ plan, index.updates[n]? = some plan ∧ index.footer.dictionaries[n]? = some plan.original.descriptor ∧
      UpdateWire limits plan event :=
  Compressed.Delta.update_exact (profile := Internal.profile limits)
    (Lz4.Linked.Internal.expand_sound (codec limits)) index selected

/-- The final footer fold preserves the schema type of each ID and all its cells. -/
theorem Index.final_typed {limits : Limits} {input : KBytes} (index : Index limits input)
    {id : Int} {values : TypedColumn} (found : index.dictionaries.lookup id = some values) :
    (File.Mixed.Values.Internal.declarations index.footer.fields).lookup id = some values.kind ∧
      ∀ cell ∈ values.cells, CellHasType values.kind cell :=
  Compressed.Delta.final_typed (profile := Internal.profile limits)
    (Lz4.Linked.Internal.expand_sound (codec limits)) index found

/-- A record has its original footer descriptor, message and expanded typed columns. -/
theorem Index.readBatchAt_exact {limits : Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.recordIndex.records[n]? = some record ∧
      index.footer.records[n]? = some record.original.descriptor ∧
      Stream.MessageWireUsing readLz4BatchMessage (narrow limits.typed.many index.footer.fields.length)
        input record.original.descriptor.offset (record.original.descriptor.metadataLength - 8)
        record.original.block.message ∧
      record.original.block.message.bodyLength = record.original.descriptor.bodyLength ∧
      record.original.block.message.kind = .record ∧
      File.Mixed.Values.Compressed.RecordIndex.Wire (BodyWire (codec limits)) index.recordIndex record batch :=
  Compressed.Delta.readBatchAt_exact (profile := Internal.profile limits)
    (Lz4.Linked.Internal.expand_sound (codec limits)) index read

/-- The original field validity and full-width word select a slot in the final dictionary.
An absent index and a live index selecting a null cell both expand to null. -/
theorem Index.readBatchAt_slot {limits : Limits} {input : KBytes} (index : Index limits input)
    {n position row : Nat} {batch : Batch} {field : Dictionary.Field} {kind : Arrow.FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn} {slot : Option Int}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values)) (selected : indices[row]? = some slot) :
    ∃ (record : PlannedRecord (narrow limits.typed.many index.footer.fields.length) input)
      (allowance : Allowance) (logical : List Expanded) (bitmap data : Expanded) (cells : Column),
      index.footer.records[n]? = some record.original.descriptor ∧
      BodyWire (codec limits) input (layoutFields index.footer.fields) record.original.descriptor
        record.original.block.message allowance logical ∧
      (logical.drop (bufferIndex index.footer.fields position)).take 2 = [bitmap, data] ∧
      ((index.events.filter (·.id == field.id)).foldl applyToId none) = some ⟨kind, cells⟩ ∧
      IndexCellWireWith indexType.signed indexType.width bitmap.bytes data.bytes row slot ∧
      values.cells[row]? = referenceCell cells slot ∧
      (slot = none → values.cells[row]? = some none) ∧
      (∀ i : Int, slot = some i → 0 ≤ i → cells[i.toNat]? = some none → values.cells[row]? = some none) :=
  Values.Delta.replay_lookup index.events field.id ▸
    Compressed.Delta.readBatchAt_slot (profile := Internal.profile limits)
      (Lz4.Linked.Internal.expand_sound (codec limits))
      (Lz4.Linked.Internal.node_count (codec limits)) index read fieldAt columnAt selected

theorem Index.observe_indexed {limits : Limits} {input : KBytes} (index : Index limits input) :
    (∀ n, n < index.observe.batches.length → index.readBatchAt n = .ok index.observe.batches[n]?) ∧
    (index.observe.failure = none → ∀ n, index.readBatchAt n = .ok index.observe.batches[n]?) := by
  have agreement := File.Internal.observePrefix_indexed index.recordIndex.readRecord index.recordIndex.records
  exact ⟨agreement.1, agreement.2.1⟩

theorem Index.observe_failure {limits : Limits} {input : KBytes} (index : Index limits input)
    {err : File.Mixed.Values.Lz4.Linked.BatchError} (failed : index.observe.failure = some err) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error err ∧
      ∃ descriptor, index.footer.records[n]? = some descriptor ∧ err.offset = descriptor.offset :=
  Compressed.observe_failureUsing index.recordIndex failed

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Delta
