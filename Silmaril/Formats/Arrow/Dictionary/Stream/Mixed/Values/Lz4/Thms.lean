module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4

open BodyCompression.Lz4Frame (Expanded)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Internal (State bodyLimits workBeforeExpansion)
open Many.Internal (forWidth)

theorem Internal.expand_sound (limits : Limits) :
    Compressed.ExpandSound (Internal.profile limits) (Internal.spec limits) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.expand_sound limits

/-- Successful opening exposes exactly the checked prefix from the original
carrier. The trace reaches exact EOS or stops at the next frame's refusal. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.read_wire success

theorem Internal.expand_body_wire {limits : Limits} {ipc : Arrow.Limits} {input : KBytes}
    {fields : List Arrow.Field} {state : State} {structural size : Nat} {message : BatchMessage}
    {logical : List Expanded} (wf : input.wf = true)
    (success : Internal.expandBody limits ipc input fields state structural size message = .ok logical) :
    BodyWire limits input fields state structural size message logical :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.expand_body_wire wf success

theorem Internal.decode_base_wire {kind : Arrow.FieldType} {nodes : List FieldNode}
    {logical : List Expanded} {column : TypedColumn}
    (success : Internal.decodeBase kind nodes logical = .ok column) :
    column.kind = kind ∧ BaseColumnWire kind nodes logical column.cells :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.decode_base_wire success

/-- Select a logical buffer and its exact original physical span by the
same descriptor ordinal. The codec witness interprets the original slice. -/
theorem BodyWire.buffer_at {limits : Limits} {input : KBytes} {fields : List Arrow.Field}
    {state : State} {structural size : Nat} {message : BatchMessage} {logical : List Expanded}
    (wire : BodyWire limits input fields state structural size message logical)
    {ordinal : Nat} {descriptor : Buffer} (selected : message.metadata.buffers[ordinal]? = some descriptor) :
    ∃ body buffer, logical[ordinal]? = some buffer ∧ buffer.plan.wire = descriptor ∧
      BodyCompression.Lz4Frame.BufferWire
        (bodyLimits limits state (workBeforeExpansion structural size message)) body buffer ∧
      (body.slice descriptor.offset descriptor.length).toList =
        (input.toList.drop (state.cursor.offset + 8 + size + descriptor.offset)).take descriptor.length :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.buffer_at wire selected

theorem TraceWire.base_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ seen entries state accepted,
      BaseWire limits (forWidth limits.typed trace.fields.length) input trace.fields seen entries state accepted ∧
      accepted.id = id ∧ accepted.values = values :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.base_uses_schema wire member

theorem TraceWire.batch_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {batch : Batch} (member : batch ∈ trace.batches) :
    ∃ rows state accepted,
      RecordWire limits (forWidth limits.typed trace.fields.length) input trace.fields trace.bases
        (rowWork trace.fields) rows state accepted ∧ accepted.batch = batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.batch_uses_schema wire member

/-- The full optional index, its logical validity/data buffers, schema-ID
lookup and selected cell remain related. A null index and a live lookup
of a null dictionary cell retain different original slot observations. -/
theorem dictionary_slot {bases : Bases} {field : Field} {kind : Arrow.FieldType}
    {index : DictionaryIndexType} {node : FieldNode} {logical : List Expanded}
    {indices : Signed.Indices} {values : TypedColumn}
    (column : ColumnWireUsing bases Expanded.bytes (.dictionary field kind index)
      node logical (.dictionary indices values)) {row : Nat} {slot : Option Int}
    (selected : indices[row]? = some slot) :
    ∃ bitmap data cells output, logical = [bitmap, data] ∧ bases.lookup field.id = some ⟨kind, cells⟩ ∧
      Signed.IndexCellWireWith index.signed index.width bitmap.bytes data.bytes row slot ∧
      values.cells[row]? = some output ∧ Signed.referenceCell cells slot = some output :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.dictionary_slot column selected

theorem TraceWire.dictionary_cells_typed {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {field : Field} {kind : Arrow.FieldType}
    {index : DictionaryIndexType} {node : FieldNode} {logical : List Expanded}
    {indices : Signed.Indices} {values : TypedColumn}
    (column : ColumnWireUsing trace.bases Expanded.bytes (.dictionary field kind index)
      node logical (.dictionary indices values)) {cell : Option Value} (member : cell ∈ values.cells) :
    CellHasType kind cell :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.dictionary_cells_typed wire column member

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4
