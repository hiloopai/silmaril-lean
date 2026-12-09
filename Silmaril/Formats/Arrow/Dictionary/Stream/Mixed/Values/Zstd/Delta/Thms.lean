module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Thms
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values (Batch TypedColumn rowWork bufferIndex ColumnsWireUsing)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta (Event replay)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Internal (ActiveState)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal (forWidth recordFrameWork)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Internal (Cursor)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd (BodyWire)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Internal (layoutFields)
open _root_.Silmaril.Formats.Arrow.BodyCompression (ExpandedBuffer)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (IndexCellWireWith)

theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : Stream.Mixed.Values.Zstd.Delta.read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.read_wire success

theorem event_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {event : Event}
    (events : trace.events = earlier ++ event :: later) :
    ∃ (before after : Cursor (ActiveState trace.fields)),
      before.bindings.active.bases = replay trace.bases earlier ∧
      EventWire limits.zstd (forWidth limits.zstd.typed trace.fields.length) input before event after :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.event_at wire events

theorem base_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ seen entries state accepted,
      Stream.Mixed.Values.Zstd.BaseWire limits.zstd (forWidth limits.zstd.typed trace.fields.length)
        input trace.fields seen entries state accepted ∧ accepted.id = id ∧ accepted.values = values :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.base_at wire member

theorem record_preserved {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {batch : Batch}
    (events : trace.events = earlier ++ .record batch :: later) :
    ∃ (state : Stream.Mixed.Values.Zstd.Internal.State) (size : Nat) (message : BatchMessage)
        (logical : List ExpandedBuffer) (charge : BodyCompression.Stream.Budget),
      Stream.MessageWireUsing readZstdBatchMessage (forWidth limits.zstd.typed trace.fields.length)
        input state.cursor.offset size message ∧ message.kind = .record ∧
      BodyWire limits.zstd input (layoutFields trace.fields) state
        (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
        size message logical charge ∧
      ColumnsWireUsing (replay trace.bases earlier) ExpandedBuffer.bytes trace.fields
        message.metadata.nodes logical batch ∧
      ColumnsWireUsing (replay trace.bases trace.events) ExpandedBuffer.bytes trace.fields
        message.metadata.nodes logical batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.record_preserved wire events

/-- Original record descriptors determine the full-width optional slot
and the exact value in the dictionary at that frame. -/
theorem record_slot {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {batch : Batch}
    (events : trace.events = earlier ++ .record batch :: later)
    {position row : Nat} {field : Arrow.Dictionary.Field} {kind : Arrow.FieldType} {index : DictionaryIndexType}
    {indices : List (Option Int)} {values : TypedColumn} {slot : Option Int}
    (fieldAt : trace.fields[position]? = some (.dictionary field kind index))
    (columnAt : batch[position]? = some (.dictionary indices values))
    (selected : indices[row]? = some slot) :
    ∃ (state : Stream.Mixed.Values.Zstd.Internal.State) (size : Nat) (message : BatchMessage)
        (logical : List ExpandedBuffer) (charge : BodyCompression.Stream.Budget)
        (bitmap data : ExpandedBuffer) (cells : Arrow.Column) (output : Option Arrow.Value),
      Stream.MessageWireUsing readZstdBatchMessage (forWidth limits.zstd.typed trace.fields.length)
        input state.cursor.offset size message ∧
      BodyWire limits.zstd input (layoutFields trace.fields) state
        (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
        size message logical charge ∧
      (logical.drop (bufferIndex trace.fields position)).take 2 = [bitmap, data] ∧
      (replay trace.bases earlier).lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith index.signed index.width bitmap.bytes data.bytes row slot ∧
      values.cells[row]? = some output ∧ Stream.Mixed.Signed.referenceCell cells slot = some output :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.record_slot wire events fieldAt columnAt selected

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta
