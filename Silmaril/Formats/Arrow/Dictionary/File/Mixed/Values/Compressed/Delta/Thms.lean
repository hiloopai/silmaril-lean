module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta

open File.Mixed.Values.Delta (Update replay applyToId)
open File.Many (narrow)
open Stream.Mixed.Values (Batch CellHasType TypedColumn bufferIndex)
open Stream.Mixed.Values.Compressed.Internal (layoutFields)
open Stream.Mixed.Signed (Indices IndexCellWireWith referenceCell)

variable {α β ε : Type} {profile : File.Mixed.Values.Compressed.Profile α β ε}
  {bodyWire : File.Mixed.Values.Compressed.BodyRelation α β}

theorem final_lookup {limits : Values.Delta.Limits} {input : KBytes} (index : Index profile limits input)
    (id : Int) :
    index.dictionaries.lookup id = (index.events.filter (·.id == id)).foldl applyToId none := by
  rw [index.final, Values.Delta.replay_lookup]

theorem update_exact {limits : File.Mixed.Values.Delta.Limits} {input : KBytes} (sound : File.Mixed.Values.Compressed.ExpandSound profile bodyWire) (index : Index profile limits input)
    {n : Nat} {event : Update} (selected : index.events[n]? = some event) :
    ∃ plan, index.updates[n]? = some plan ∧ index.footer.dictionaries[n]? = some plan.original.descriptor ∧
      UpdateWire profile bodyWire plan event :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.update_exact sound index selected

theorem final_typed {limits : File.Mixed.Values.Delta.Limits} {input : KBytes} (sound : File.Mixed.Values.Compressed.ExpandSound profile bodyWire) (index : Index profile limits input)
    {id : Int} {values : TypedColumn} (found : index.dictionaries.lookup id = some values) :
    (File.Mixed.Values.Internal.declarations index.footer.fields).lookup id = some values.kind ∧
      ∀ cell ∈ values.cells, CellHasType values.kind cell :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.final_typed sound index found

theorem readBatchAt_exact {limits : File.Mixed.Values.Delta.Limits} {input : KBytes} (sound : File.Mixed.Values.Compressed.ExpandSound profile bodyWire) (index : Index profile limits input)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.recordIndex.records[n]? = some record ∧
      index.footer.records[n]? = some record.original.descriptor ∧
      Stream.MessageWireUsing profile.parse (narrow limits.many index.footer.fields.length)
        input record.original.descriptor.offset (record.original.descriptor.metadataLength - 8)
        record.original.block.message ∧
      record.original.block.message.bodyLength = record.original.descriptor.bodyLength ∧
      record.original.block.message.kind = .record ∧
      File.Mixed.Values.Compressed.RecordIndex.Wire bodyWire index.recordIndex record batch :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.readBatchAt_exact sound index read

theorem readBatchAt_slot {limits : File.Mixed.Values.Delta.Limits} {input : KBytes} (sound : File.Mixed.Values.Compressed.ExpandSound profile bodyWire) (nodes : File.Mixed.Values.Compressed.NodeCountSound bodyWire)
    (index : Index profile limits input)
    {n position row : Nat} {batch : Batch} {field : Dictionary.Field} {kind : Arrow.FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn} {slot : Option Int}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values)) (selected : indices[row]? = some slot) :
    ∃ (record : File.Mixed.Values.Compressed.Internal.PlannedRecord profile.parse α ε (narrow limits.many index.footer.fields.length) input)
      (allowance : α) (logical : List β) (bitmap data : β) (cells : Column),
      index.footer.records[n]? = some record.original.descriptor ∧
      bodyWire input (layoutFields index.footer.fields) record.original.descriptor
        record.original.block.message allowance logical ∧
      (logical.drop (bufferIndex index.footer.fields position)).take 2 = [bitmap, data] ∧
      (replay index.events).lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith indexType.signed indexType.width (profile.bytes bitmap) (profile.bytes data) row slot ∧
      values.cells[row]? = referenceCell cells slot ∧
      (slot = none → values.cells[row]? = some none) ∧
      (∀ i : Int, slot = some i → 0 ≤ i → cells[i.toNat]? = some none → values.cells[row]? = some none) :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.readBatchAt_slot sound nodes index read fieldAt columnAt selected

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta
