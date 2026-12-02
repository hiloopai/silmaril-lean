module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Readback
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd

open BodyCompression (ExpandedBuffer)
open BodyCompression.Stream (Budget)
open Many.Internal (forWidth)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Internal (State bodyLimits)
open Compressed.Internal (workBeforeExpansion)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (IndexCellWireWith referenceCell)

theorem Internal.expand_sound (limits : Limits) :
    Compressed.ExpandSound (Internal.profile limits) (Internal.spec limits) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.expand_sound limits

/-- The typed trace witnesses the original Schema, all completed frames,
and exact EOS or the first refusal at its original location. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.read_wire success

/-- The logical buffer belongs to the same ordinal as its original wire
descriptor, including the length prefix when present. -/
theorem BodyWire.buffer_at {limits : Limits} {input : KBytes} {fields : List Arrow.Field}
    {state : State} {structural size : Nat} {message : BatchMessage}
    {logical : List ExpandedBuffer} {charge : Budget}
    (wire : BodyWire limits input fields state structural size message logical charge)
    {ordinal : Nat} {descriptor : Buffer} (selected : message.metadata.buffers[ordinal]? = some descriptor) :
    ∃ body buffer, logical[ordinal]? = some buffer ∧ buffer.plan.wire = descriptor ∧
      BodyCompression.BufferWire (bodyLimits limits state (workBeforeExpansion structural size message)) body buffer ∧
      (body.slice descriptor.offset descriptor.length).toList =
        (input.toList.drop (state.cursor.offset + 8 + size + descriptor.offset)).take descriptor.length :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.buffer_at wire selected

theorem TraceWire.base_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ seen entries state accepted,
      BaseWire limits (forWidth limits.typed trace.fields.length) input trace.fields seen entries state accepted ∧
      accepted.id = id ∧ accepted.values = values :=
  Compressed.base_uses_schema wire member

theorem TraceWire.batch_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {batch : Batch} (member : batch ∈ trace.batches) :
    ∃ rows state accepted,
      RecordWire limits (forWidth limits.typed trace.fields.length) input trace.fields trace.bases
        (rowWork trace.fields) rows state accepted ∧ accepted.batch = batch :=
  Compressed.batch_uses_schema wire member

/-- An optional index preserves its full-width word and validity bit. The
separate schema-ID reference interprets live slots, including null cells. -/
theorem dictionary_slot {bases : Bases} {field : Field} {kind : Arrow.FieldType}
    {index : DictionaryIndexType} {node : FieldNode} {logical : List ExpandedBuffer}
    {indices : Signed.Indices} {values : TypedColumn}
    (column : ColumnWireUsing bases ExpandedBuffer.bytes (.dictionary field kind index)
      node logical (.dictionary indices values)) {row : Nat} {slot : Option Int}
    (selected : indices[row]? = some slot) :
    ∃ bitmap data cells output, logical = [bitmap, data] ∧ bases.lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith index.signed index.width bitmap.bytes data.bytes row slot ∧
      values.cells[row]? = some output ∧ Signed.referenceCell cells slot = some output :=
  Compressed.dictionary_slot column selected

theorem TraceWire.dictionary_cells_typed {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {field : Field} {kind : Arrow.FieldType}
    {index : DictionaryIndexType} {node : FieldNode} {logical : List ExpandedBuffer}
    {indices : Signed.Indices} {values : TypedColumn}
    (column : ColumnWireUsing trace.bases ExpandedBuffer.bytes (.dictionary field kind index)
      node logical (.dictionary indices values)) {cell : Option Value} (member : cell ∈ values.cells) :
    CellHasType kind cell :=
  Compressed.dictionary_cells_typed wire column member

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd
