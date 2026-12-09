module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed

open Silmaril.Formats
open Silmaril.Formats.Arrow (EnvelopeWire FieldNode Field Value Column)
open Silmaril.Formats.Arrow.Dictionary (BatchMessage MixedValueField DictionaryIndexType readMixedValueCompressedFields)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values (Bases Batch TypedColumn CellHasType baseField
  baseDeclarations dictionaryFields rowWork ColumnWireUsing)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Internal
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Internal (Binding)
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal (BasePass BaseStep Cursor baseFrameWork
  forWidth nextBaseWith nextRecordFrame readBasesWith recordFrameWork readBaseBodyWith)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Internal (RecordStep readRecordsUsing)

variable {σ β ε τ : Type} {profile : Profile σ β ε τ} {spec : WireSpec σ β}

theorem expand_body_using_wire {result : Type} {typedError : Arrow.Dictionary.Stream.Mixed.Values.Error → ε}
    {physicalError : Nat → Nat → ε} {expand : Nat → KBytes → Except ε result}
    {ipc : Arrow.Limits} {input : KBytes} {fields : List Arrow.Field} {cursor : Cursor}
    {physical structural size : Nat} {message : BatchMessage} {output : result} (wf : input.wf = true)
    (success : expandBodyUsing typedError physicalError expand ipc input fields cursor physical structural size
      message = .ok output) :
    ∃ body, body.len = message.bodyLength ∧ body.wf = true ∧
      body.toList = (input.toList.drop (cursor.offset + 8 + size)).take message.bodyLength ∧
      message.metadata.Fits fields body.len ∧
      expand (workBeforeExpansion structural size message) body = .ok output ∧
      message.bodyLength ≤ physical ∧ workBeforeExpansion structural size message ≤ cursor.work :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.expand_body_using_wire wf success

theorem decode_base_wire {bytes : β → KBytes} {typedError : Arrow.Dictionary.Stream.Mixed.Values.Error → ε}
    {kind : Arrow.FieldType} {nodes : List FieldNode}
    {logical : List β} {column : TypedColumn}
    (success : decodeBase bytes typedError kind nodes logical = .ok column) :
    column.kind = kind ∧ BaseColumnWire bytes kind nodes logical column.cells :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.decode_base_wire success

theorem bases_wire {frameLimits : Arrow.Dictionary.Stream.Limits} {input : KBytes}
    {fields : List MixedValueField} (sound : ExpandSound profile spec) (wf : input.wf = true)
    (fuel entries : Nat) (state : σ) (seen : Bases) :
    BasesWire profile spec frameLimits input fields fuel entries state seen
      (readBasesWith (nextBase profile frameLimits input fields) fuel entries state seen) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.bases_wire sound wf fuel entries state seen

theorem base_member {frameLimits : Arrow.Dictionary.Stream.Limits}
    {input : KBytes} {fields : List MixedValueField} {fuel entries : Nat} {state : σ}
    {seen : Bases} {pass : BasePass TypedColumn σ ε}
    (wire : BasesWire profile spec frameLimits input fields fuel entries state seen pass)
    {id : Int} {values : TypedColumn} (member : (id, values) ∈ pass.seen) (new : (id, values) ∉ seen) :
    ∃ prior remaining start accepted,
      BaseWire profile spec frameLimits input fields prior remaining start accepted ∧
      accepted.id = id ∧ accepted.values = values :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.base_member wire member new

theorem read_record_wire {frameLimits : Arrow.Dictionary.Stream.Limits} {input : KBytes}
    {bases : Bases} {bindings : List (Binding bases)} {perRow rows size : Nat}
    {state : σ} {message : BatchMessage} {accepted : RecordStep Batch σ}
    (sound : ExpandSound profile spec) (wf : input.wf = true)
    (original : MessageWire profile frameLimits input (profile.cursor state).offset size message)
    (tag : message.kind = .record)
    (decoded : readRecord profile frameLimits input bindings perRow rows state size message = .ok accepted) :
    RecordWire profile spec frameLimits input (bindings.map Binding.field) bases perRow rows state accepted :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.read_record_wire sound wf original tag decoded

theorem read_wire {limits : Arrow.Dictionary.Stream.Mixed.Values.Limits} {initial : Cursor → σ}
    {input : KBytes} {trace : Trace τ} (sound : ExpandSound profile spec)
    (success : Arrow.Dictionary.Stream.Mixed.Values.Compressed.read profile limits initial input = .ok trace) :
    TraceWire profile spec limits initial input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.read_wire sound success

theorem base_uses_schema {limits : Arrow.Dictionary.Stream.Mixed.Values.Limits} {initial : Cursor → σ}
    {input : KBytes} {trace : Trace τ}
    (wire : TraceWire profile spec limits initial input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ seen entries state accepted,
      BaseWire profile spec (forWidth limits trace.fields.length) input trace.fields seen entries state accepted ∧
      accepted.id = id ∧ accepted.values = values :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.base_uses_schema wire member

theorem batch_uses_schema {limits : Arrow.Dictionary.Stream.Mixed.Values.Limits} {initial : Cursor → σ}
    {input : KBytes} {trace : Trace τ}
    (wire : TraceWire profile spec limits initial input trace) {batch : Batch} (member : batch ∈ trace.batches) :
    ∃ rows state accepted,
      RecordWire profile spec (forWidth limits trace.fields.length) input trace.fields trace.bases
        (rowWork trace.fields) rows state accepted ∧ accepted.batch = batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.batch_uses_schema wire member

theorem dictionary_cells_typed {limits : Arrow.Dictionary.Stream.Mixed.Values.Limits} {initial : Cursor → σ}
    {input : KBytes} {trace : Trace τ}
    (wire : TraceWire profile spec limits initial input trace) {field : Arrow.Dictionary.Field}
    {kind : Arrow.FieldType} {index : DictionaryIndexType} {node : FieldNode} {logical : List β}
    {indices : Arrow.Dictionary.Stream.Mixed.Signed.Indices} {values : TypedColumn}
    (column : ColumnWireUsing trace.bases profile.bytes (.dictionary field kind index)
      node logical (.dictionary indices values)) {cell : Option Value} (member : cell ∈ values.cells) :
    CellHasType kind cell :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.dictionary_cells_typed wire column member

open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (referenceCell IndexCellWireWith)

theorem dictionary_slot {bytes : β → KBytes} {bases : Bases} {field : Arrow.Dictionary.Field} {kind : Arrow.FieldType}
    {index : DictionaryIndexType} {node : FieldNode} {logical : List β}
    {indices : List (Option Int)} {values : TypedColumn}
    (column : ColumnWireUsing bases bytes (.dictionary field kind index)
      node logical (.dictionary indices values)) {row : Nat} {slot : Option Int}
    (selected : indices[row]? = some slot) :
    ∃ bitmap data cells output, logical = [bitmap, data] ∧ bases.lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith index.signed index.width (bytes bitmap) (bytes data) row slot ∧
      values.cells[row]? = some output ∧ Signed.referenceCell cells slot = some output :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.dictionary_slot column selected

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed
