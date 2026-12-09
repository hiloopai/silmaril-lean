module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Thms
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values (Batch TypedColumn baseField rowWork bufferIndex ColumnsWireUsing)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta (Event replay)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Internal (ActiveState)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal (forWidth recordFrameWork)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Internal (Cursor)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4 (BodyWire)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Internal (layoutFields)
open _root_.Silmaril.Formats.Arrow.BodyCompression.Lz4Frame (Expanded)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (IndexCellWireWith)

theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : Stream.Mixed.Values.Lz4.Delta.read limits input = .ok trace) : TraceWire limits input trace :=
  Compressed.Delta.read_wire (Lz4.Internal.expand_sound limits.lz4) success

theorem event_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {event : Event}
    (events : trace.events = earlier ++ event :: later) :
    ∃ (before after : Cursor (ActiveState trace.fields)),
      before.bindings.active.bases = replay trace.bases earlier ∧
      EventWire limits.lz4 (forWidth limits.lz4.typed trace.fields.length) input before event after :=
  Compressed.Delta.event_at wire events

theorem base_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ seen entries state accepted,
      Stream.Mixed.Values.Lz4.BaseWire limits.lz4 (forWidth limits.lz4.typed trace.fields.length)
        input trace.fields seen entries state accepted ∧ accepted.id = id ∧ accepted.values = values :=
  Compressed.Delta.base_at wire member

/-- A typed append carries its original frame and validated value buffers for its active ID. -/
theorem append_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {id : Int} {values : TypedColumn}
    (events : trace.events = earlier ++ .append id values :: later) :
    ∃ (state : Stream.Mixed.Values.Lz4.Internal.State) (size work : Nat) (message : BatchMessage)
        (logical : List Expanded) (current : Arrow.Column),
      (replay trace.bases earlier).lookup id = some ⟨values.kind, current⟩ ∧
      Stream.MessageWireUsing readLz4BatchMessage (forWidth limits.lz4.typed trace.fields.length)
        input state.cursor.offset size message ∧ message.kind = .dictionary id true ∧
      BodyWire limits.lz4 input [baseField values.kind] state work size message logical ∧
      Stream.Mixed.Values.Lz4.BaseColumnWire values.kind message.metadata.nodes logical values.cells :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.append_at wire events

theorem record_preserved {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {batch : Batch}
    (events : trace.events = earlier ++ .record batch :: later) :
    ∃ (state : Stream.Mixed.Values.Lz4.Internal.State) (size : Nat) (message : BatchMessage)
        (logical : List Expanded),
      Stream.MessageWireUsing readLz4BatchMessage (forWidth limits.lz4.typed trace.fields.length)
        input state.cursor.offset size message ∧ message.kind = .record ∧
      BodyWire limits.lz4 input (layoutFields trace.fields) state
        (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
        size message logical ∧
      ColumnsWireUsing (replay trace.bases earlier) Expanded.bytes trace.fields
        message.metadata.nodes logical batch ∧
      ColumnsWireUsing (replay trace.bases trace.events) Expanded.bytes trace.fields
        message.metadata.nodes logical batch :=
  Compressed.Delta.record_preserved wire events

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
    ∃ (state : Stream.Mixed.Values.Lz4.Internal.State) (size : Nat) (message : BatchMessage)
        (logical : List Expanded)
        (bitmap data : Expanded) (cells : Arrow.Column) (output : Option Arrow.Value),
      Stream.MessageWireUsing readLz4BatchMessage (forWidth limits.lz4.typed trace.fields.length)
        input state.cursor.offset size message ∧
      BodyWire limits.lz4 input (layoutFields trace.fields) state
        (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
        size message logical ∧
      (logical.drop (bufferIndex trace.fields position)).take 2 = [bitmap, data] ∧
      (replay trace.bases earlier).lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith index.signed index.width bitmap.bytes data.bytes row slot ∧
      values.cells[row]? = some output ∧ Stream.Mixed.Signed.referenceCell cells slot = some output :=
  Compressed.Delta.record_slot wire events fieldAt columnAt selected

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta
