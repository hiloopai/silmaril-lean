module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta

open Silmaril.Formats.Arrow hiding Error Limits
open Silmaril.Formats.Arrow.Dictionary
open Stream.Mixed.Values (Batch Bases TypedColumn baseField rowWork bufferIndex ColumnsWireUsing)
open Stream.Mixed.Values.Delta (Event replay)
open Stream.Mixed.Values.Zstd.Delta
open Stream.Mixed.Values.Zstd.Delta.Internal (ActiveState settings)
open Stream.Many.Internal (forWidth recordFrameWork)
open Stream.Many.Delta.Internal (Cursor)
open Stream.Mixed.Values.Zstd (BodyWire)
open Stream.Mixed.Values.Compressed.Internal (layoutFields)
open BodyCompression (ExpandedBuffer)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (IndexCellWireWith)

theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : Stream.Mixed.Values.Zstd.Delta.read limits input = .ok trace) : TraceWire limits input trace :=
  Stream.Mixed.Values.Compressed.Delta.read_wire (Stream.Mixed.Values.Zstd.Internal.expand_sound limits.zstd) success

theorem event_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {event : Event}
    (events : trace.events = earlier ++ event :: later) :
    ∃ (before after : Cursor (ActiveState trace.fields)),
      before.bindings.active.bases = replay trace.bases earlier ∧
      EventWire limits.zstd (forWidth limits.zstd.typed trace.fields.length) input before event after :=
  Stream.Mixed.Values.Compressed.Delta.event_at wire events

theorem base_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ seen entries state accepted,
      Stream.Mixed.Values.Zstd.BaseWire limits.zstd (forWidth limits.zstd.typed trace.fields.length)
        input trace.fields seen entries state accepted ∧ accepted.id = id ∧ accepted.values = values :=
  Stream.Mixed.Values.Compressed.Delta.base_at wire member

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
        message.metadata.nodes logical batch := by
  obtain ⟨state, size, message, logical, frame, kind, ⟨charge, body⟩, earlier, later⟩ :=
    Stream.Mixed.Values.Compressed.Delta.record_preserved wire events
  exact ⟨state, size, message, logical, charge, frame, kind, body, earlier, later⟩

theorem record_slot {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {batch : Batch}
    (events : trace.events = earlier ++ .record batch :: later)
    {position row : Nat} {field : Silmaril.Formats.Arrow.Dictionary.Field} {kind : Silmaril.Formats.Arrow.FieldType} {index : DictionaryIndexType}
    {indices : List (Option Int)} {values : TypedColumn} {slot : Option Int}
    (fieldAt : trace.fields[position]? = some (.dictionary field kind index))
    (columnAt : batch[position]? = some (.dictionary indices values))
    (selected : indices[row]? = some slot) :
    ∃ (state : Stream.Mixed.Values.Zstd.Internal.State) (size : Nat) (message : BatchMessage)
        (logical : List ExpandedBuffer) (charge : BodyCompression.Stream.Budget)
        (bitmap data : ExpandedBuffer) (cells : Silmaril.Formats.Arrow.Column) (output : Option Silmaril.Formats.Arrow.Value),
      Stream.MessageWireUsing readZstdBatchMessage (forWidth limits.zstd.typed trace.fields.length)
        input state.cursor.offset size message ∧
      BodyWire limits.zstd input (layoutFields trace.fields) state
        (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
        size message logical charge ∧
      (logical.drop (bufferIndex trace.fields position)).take 2 = [bitmap, data] ∧
      (replay trace.bases earlier).lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith index.signed index.width bitmap.bytes data.bytes row slot ∧
      values.cells[row]? = some output ∧ Stream.Mixed.Signed.referenceCell cells slot = some output := by
  obtain ⟨state, size, message, logical, bitmap, data, cells, output, frame, ⟨charge, body⟩, buffers, lookup, original, value, reference⟩ :=
    Stream.Mixed.Values.Compressed.Delta.record_slot wire events fieldAt columnAt selected
  exact ⟨state, size, message, logical, charge, bitmap, data, cells, output, frame, body, buffers, lookup, original, value, reference⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta
