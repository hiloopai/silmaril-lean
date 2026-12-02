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
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values (Batch TypedColumn ObservedColumn
  arity bufferIndex CellHasType ColumnWireUsing)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (Indices IndexCellWireWith referenceCell)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Internal (layoutFields)

variable {α β ε : Type} {profile : Profile α β ε} {bodyWire : BodyRelation α β}

theorem schema_exact {limits : Arrow.Dictionary.File.Mixed.Values.Limits} {input : KBytes} (index : Index profile limits input) :
    ∃ size, Arrow.readEnvelope limits.file.ipc input 8 = .ok (.metadata size) ∧
      (input.slice 16 size).toList = (input.toList.drop 16).take size ∧
      profile.schema limits.file.ipc (input.slice 16 size) =
        .ok (index.footer.compressedBody, index.footer.fields) :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.schema_exact index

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
      RecordWire bodyWire index record batch :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.readBatchAt_exact sound index read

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
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.readBatchAt_field
    sound layout_sound index read fieldAt columnAt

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
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.readBatchAt_slot
    sound layout_sound index read fieldAt columnAt selected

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
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.observe_failure index failed

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed
