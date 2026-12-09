module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open File.Mixed.Values.Zstd.Delta
open File.Mixed.Values.Zstd.Delta.Internal (codec profile)
open File.Mixed.Values.Zstd (BodyWire)
open File.Mixed.Values.Zstd.Internal (Allowance PlannedRecord)
open File.Mixed.Values.Delta (Update replay applyToId)
open File.Many (narrow)
open Stream.Mixed.Values (Batch CellHasType TypedColumn baseField bufferIndex)
open Stream.Mixed.Values.Compressed.Internal (layoutFields)
open Stream.Mixed.Signed (Indices IndexCellWireWith referenceCell)
open BodyCompression (ExpandedBuffer)

private theorem expand_sound (limits : File.Mixed.Values.Zstd.Delta.Limits) :
    File.Mixed.Values.Compressed.ExpandSound (profile limits) (BodyWire (codec limits)) :=
  File.Mixed.Values.Zstd.Internal.expand_sound (codec limits)

theorem update_exact {limits : File.Mixed.Values.Zstd.Delta.Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {event : Update} (selected : index.events[n]? = some event) :
    ∃ plan, index.updates[n]? = some plan ∧ index.footer.dictionaries[n]? = some plan.original.descriptor ∧
      UpdateWire limits plan event :=
  File.Mixed.Values.Compressed.Delta.update_exact (expand_sound limits) index selected

theorem final_typed {limits : File.Mixed.Values.Zstd.Delta.Limits} {input : KBytes} (index : Index limits input)
    {id : Int} {values : TypedColumn} (found : index.dictionaries.lookup id = some values) :
    (File.Mixed.Values.Internal.declarations index.footer.fields).lookup id = some values.kind ∧
      ∀ cell ∈ values.cells, CellHasType values.kind cell :=
  File.Mixed.Values.Compressed.Delta.final_typed (expand_sound limits) index found

theorem readBatchAt_exact {limits : File.Mixed.Values.Zstd.Delta.Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.recordIndex.records[n]? = some record ∧
      index.footer.records[n]? = some record.original.descriptor ∧
      Stream.MessageWireUsing readZstdBatchMessage (narrow limits.typed.many index.footer.fields.length)
        input record.original.descriptor.offset (record.original.descriptor.metadataLength - 8)
        record.original.block.message ∧
      record.original.block.message.bodyLength = record.original.descriptor.bodyLength ∧
      record.original.block.message.kind = .record ∧
      File.Mixed.Values.Compressed.RecordIndex.Wire (BodyWire (codec limits)) index.recordIndex record batch :=
  File.Mixed.Values.Compressed.Delta.readBatchAt_exact (expand_sound limits) index read

theorem readBatchAt_slot {limits : File.Mixed.Values.Zstd.Delta.Limits} {input : KBytes} (index : Index limits input)
    {n position row : Nat} {batch : Batch} {field : Dictionary.Field} {kind : FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn} {slot : Option Int}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values)) (selected : indices[row]? = some slot) :
    ∃ (record : PlannedRecord (narrow limits.typed.many index.footer.fields.length) input)
      (allowance : Allowance) (logical : List ExpandedBuffer) (bitmap data : ExpandedBuffer) (cells : Column),
      index.footer.records[n]? = some record.original.descriptor ∧
      BodyWire (codec limits) input (layoutFields index.footer.fields) record.original.descriptor
        record.original.block.message allowance logical ∧
      (logical.drop (bufferIndex index.footer.fields position)).take 2 = [bitmap, data] ∧
      (replay index.events).lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith indexType.signed indexType.width bitmap.bytes data.bytes row slot ∧
      values.cells[row]? = referenceCell cells slot ∧
      (slot = none → values.cells[row]? = some none) ∧
      (∀ i : Int, slot = some i → 0 ≤ i → cells[i.toNat]? = some none → values.cells[row]? = some none) :=
  File.Mixed.Values.Compressed.Delta.readBatchAt_slot (expand_sound limits)
    (File.Mixed.Values.Zstd.Internal.node_count (codec limits)) index read fieldAt columnAt selected

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta
