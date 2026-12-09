module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed

open Silmaril.Formats
open Silmaril.Formats.Arrow (Column FieldNode Value)
open Silmaril.Formats.Arrow.Dictionary (DictionaryIndexType MixedValueField)
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Internal
open Silmaril.Formats.Arrow.Dictionary.File.Many (narrow)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values (Bases Batch TypedColumn ObservedColumn
  arity bufferIndex CellHasType ColumnWireUsing)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (Indices IndexCellWireWith referenceCell)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Internal (layoutFields)

variable {α β ε : Type} {profile : Profile α β ε} {bodyWire : BodyRelation α β}

theorem schema_exactUsing {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes} (index : Opened profile limits input) :
    ∃ size, Arrow.readEnvelope limits.file.ipc input 8 = .ok (.metadata size) ∧
      (input.slice 16 size).toList = (input.toList.drop 16).take size ∧
      profile.schema limits.file.ipc (input.slice 16 size) =
        .ok (index.footer.compressedBody, index.footer.fields) :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.schema_exactUsing index

theorem dictionary_wire {input : KBytes} {ipc : Arrow.Limits} {kind : Arrow.FieldType}
    {descriptor : Arrow.FileBlock} {message : Arrow.Dictionary.BatchMessage} {allowance : α}
    {values : TypedColumn} (sound : ExpandSound profile bodyWire) (source : input.wf = true)
    (read : readDictionary profile ipc input kind descriptor message allowance = .ok values) :
    values.kind = kind ∧ ∃ logical,
      bodyWire input [Arrow.Dictionary.Stream.Mixed.Values.baseField kind] descriptor message allowance logical ∧
      Arrow.Dictionary.Stream.Mixed.Values.Compressed.BaseColumnWire profile.bytes kind message.metadata.nodes
        logical values.cells :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.dictionary_wire sound source read

theorem readBatchAt_exactUsing {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes}
    (sound : ExpandSound profile bodyWire) {footer : Arrow.Dictionary.Lz4MixedValueFileFooter} {bases : Bases}
    (index : RecordIndex profile limits input footer bases)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ footer.records[n]? = some record.original.descriptor ∧
      RecordIndex.Wire bodyWire index record batch :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.readBatchAt_exactUsing sound index read

theorem readBatchAt_fieldUsing {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes}
    (sound : ExpandSound profile bodyWire) (layout_sound : NodeCountSound bodyWire)
    {footer : Arrow.Dictionary.Lz4MixedValueFileFooter} {bases : Bases}
    (index : RecordIndex profile limits input footer bases)
    {n position : Nat} {batch : Batch} {field : MixedValueField} {column : ObservedColumn}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : footer.fields[position]? = some field) (columnAt : batch[position]? = some column) :
    ∃ (record : PlannedRecord profile.parse α ε (narrow limits footer.fields.length) input)
      (allowance : α) (logical : List β) (node : FieldNode),
      footer.records[n]? = some record.original.descriptor ∧
      bodyWire input (layoutFields footer.fields) record.original.descriptor record.original.block.message
        allowance logical ∧ record.original.block.message.metadata.nodes[position]? = some node ∧
      ColumnWireUsing bases profile.bytes field node
        ((logical.drop (bufferIndex footer.fields position)).take (arity field)) column :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.readBatchAt_fieldUsing sound layout_sound index read fieldAt columnAt

theorem readBatchAt_slotUsing {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes}
    (sound : ExpandSound profile bodyWire) (layout_sound : NodeCountSound bodyWire)
    {footer : Arrow.Dictionary.Lz4MixedValueFileFooter} {bases : Bases}
    (index : RecordIndex profile limits input footer bases)
    {n position row : Nat} {batch : Batch} {field : Arrow.Dictionary.Field} {kind : Arrow.FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn} {slot : Option Int}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values)) (selected : indices[row]? = some slot) :
    ∃ (record : PlannedRecord profile.parse α ε (narrow limits footer.fields.length) input)
      (allowance : α) (logical : List β) (bitmap data : β)
      (cells : Column) (output : Option Value),
      footer.records[n]? = some record.original.descriptor ∧
      bodyWire input (layoutFields footer.fields) record.original.descriptor record.original.block.message
        allowance logical ∧
      (logical.drop (bufferIndex footer.fields position)).take 2 = [bitmap, data] ∧
      bases.lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith indexType.signed indexType.width (profile.bytes bitmap) (profile.bytes data) row slot ∧
      values.cells[row]? = some output ∧ referenceCell cells slot = some output :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.readBatchAt_slotUsing sound layout_sound index read fieldAt columnAt selected

theorem observe_failureUsing {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes} {footer : Arrow.Dictionary.Lz4MixedValueFileFooter} {bases : Bases}
    (index : RecordIndex profile limits input footer bases)
    {err : BatchError ε} (failed : index.observe.failure = some err) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error err ∧
      ∃ descriptor, footer.records[n]? = some descriptor ∧ err.offset = descriptor.offset :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.observe_failureUsing index failed

theorem schema_exact {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes} (index : Index profile limits input) :
    ∃ size, Arrow.readEnvelope limits.file.ipc input 8 = .ok (.metadata size) ∧
      (input.slice 16 size).toList = (input.toList.drop 16).take size ∧
      profile.schema limits.file.ipc (input.slice 16 size) =
        .ok (index.footer.compressedBody, index.footer.fields) :=
  schema_exactUsing ⟨index.wireBound, index.span, index.footer, index.footerRead, index.layout⟩

theorem base_exact {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes}
    (sound : ExpandSound profile bodyWire) (index : Index profile limits input)
    {id : Int} {values : TypedColumn} (found : index.bases.lookup id = some values) :
    ∃ (n : Nat) (base : PlannedBase profile.parse α
        (Arrow.Dictionary.File.Mixed.Values.Internal.declarations index.footer.fields)
        (narrow limits index.footer.fields.length) input),
      index.basePlans[n]? = some base ∧ index.footer.dictionaries[n]? = some base.original.descriptor ∧
      (Arrow.Dictionary.File.Mixed.Values.Internal.declarations index.footer.fields).lookup id = some values.kind ∧
      base.original.block.message.kind = .dictionary id false ∧ BaseWire profile bodyWire base values :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.base_exact sound index found

theorem readBatchAt_exact {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes}
    (sound : ExpandSound profile bodyWire) (index : Index profile limits input)
    {n : Nat} {batch : Batch} (read : index.readBatchAt n = .ok (some batch)) :
    ∃ record, index.records[n]? = some record ∧ index.footer.records[n]? = some record.original.descriptor ∧
      RecordWire bodyWire index record batch := by
  obtain ⟨record, selected, descriptor, wire⟩ := readBatchAt_exactUsing sound index.recordIndex read
  exact ⟨record, selected, descriptor, ⟨wire⟩⟩

theorem readBatchAt_field {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes}
    (sound : ExpandSound profile bodyWire) (layout_sound : NodeCountSound bodyWire)
    (index : Index profile limits input)
    {n position : Nat} {batch : Batch} {field : MixedValueField} {column : ObservedColumn}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some field) (columnAt : batch[position]? = some column) :
    ∃ (record : PlannedRecord profile.parse α ε (narrow limits index.footer.fields.length) input)
      (allowance : α) (logical : List β) (node : FieldNode),
      index.footer.records[n]? = some record.original.descriptor ∧
      bodyWire input (layoutFields index.footer.fields) record.original.descriptor record.original.block.message
        allowance logical ∧ record.original.block.message.metadata.nodes[position]? = some node ∧
      ColumnWireUsing index.bases profile.bytes field node
        ((logical.drop (bufferIndex index.footer.fields position)).take (arity field)) column :=
  readBatchAt_fieldUsing sound layout_sound index.recordIndex read fieldAt columnAt

theorem readBatchAt_slot {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes}
    (sound : ExpandSound profile bodyWire) (layout_sound : NodeCountSound bodyWire)
    (index : Index profile limits input)
    {n position row : Nat} {batch : Batch} {field : Arrow.Dictionary.Field} {kind : Arrow.FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn} {slot : Option Int}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values)) (selected : indices[row]? = some slot) :
    ∃ (record : PlannedRecord profile.parse α ε (narrow limits index.footer.fields.length) input)
      (allowance : α) (logical : List β) (bitmap data : β)
      (cells : Column) (output : Option Value),
      index.footer.records[n]? = some record.original.descriptor ∧
      bodyWire input (layoutFields index.footer.fields) record.original.descriptor record.original.block.message
        allowance logical ∧
      (logical.drop (bufferIndex index.footer.fields position)).take 2 = [bitmap, data] ∧
      index.bases.lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith indexType.signed indexType.width (profile.bytes bitmap) (profile.bytes data) row slot ∧
      values.cells[row]? = some output ∧ referenceCell cells slot = some output :=
  readBatchAt_slotUsing sound layout_sound index.recordIndex read fieldAt columnAt selected

theorem dictionary_cells_typed {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes}
    (sound : ExpandSound profile bodyWire) (layout_sound : NodeCountSound bodyWire)
    (index : Index profile limits input)
    {n position : Nat} {batch : Batch} {field : Arrow.Dictionary.Field} {kind : Arrow.FieldType}
    {indexType : DictionaryIndexType} {indices : Indices} {values : TypedColumn}
    (read : index.readBatchAt n = .ok (some batch))
    (fieldAt : index.footer.fields[position]? = some (.dictionary field kind indexType))
    (columnAt : batch[position]? = some (.dictionary indices values))
    {cell : Option Value} (member : cell ∈ values.cells) : CellHasType kind cell :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.dictionary_cells_typed
    sound layout_sound index read fieldAt columnAt member

theorem observe_failure {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes} (index : Index profile limits input)
    {err : BatchError ε} (failed : index.observe.failure = some err) :
    let n := index.observe.batches.length
    index.readBatchAt n = .error err ∧
      ∃ descriptor, index.footer.records[n]? = some descriptor ∧ err.offset = descriptor.offset :=
  observe_failureUsing index.recordIndex failed

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed
