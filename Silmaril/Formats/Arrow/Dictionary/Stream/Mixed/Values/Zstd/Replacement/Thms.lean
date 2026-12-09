module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.RecordSlot

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement

open Values (Batch TypedColumn rowWork bufferIndex)
open Values.Replacement (Event Generations replay initial)
open Values.Compressed.Internal (layoutFields)
open Zstd (BodyWire)
open Many.Internal (forWidth recordFrameWork)
open Many.Delta.Internal (Cursor)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Internal (State)
open Mixed.Signed (IndexCellWireWith)
open BodyCompression (ExpandedBuffer)

/-- Retain the complete typed event prefix through exact EOS or the first refusal. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : Stream.Mixed.Values.Zstd.Replacement.read limits input = .ok trace) : TraceWire limits input trace :=
  Compressed.Replacement.read_wire (profile := Internal.profile limits)
    (Zstd.Internal.expand_sound limits.zstd) success

/-- The completed prefix ends at the exact EOS or the first refused frame.
The terminal snapshot replays only events actually admitted. -/
theorem TailWire.end_at {limits : Limits} {ipc : Stream.Limits} {input : KBytes} {advertised : Bool}
    {fields : List MixedValueField} {start : Cursor (State fields)} {events : List Event} {stop : Termination}
    (wire : TailWire limits ipc input advertised start events stop) :
    ∃ (last : Cursor (State fields)), last.bindings.active.snapshot = replay start.bindings.active.snapshot events ∧
      EndAt limits ipc input advertised last stop :=
  Compressed.Replacement.tail_end (profile := Internal.profile limits) wire

/-- The event sees exactly the snapshot obtained by replaying its preceding
events. Dictionary updates carry their original compressed buffers and exact
allowance transition. -/
theorem TraceWire.event_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {event : Event}
    (events : trace.events = earlier ++ event :: later) :
    ∃ (before after : Cursor (State trace.fields)),
      before.bindings.active.snapshot = replay (initial trace.fields trace.bases) earlier ∧
      EventWire limits (forWidth limits.zstd.typed trace.fields.length) input trace.advertised before event after :=
  Compressed.Replacement.event_at (profile := Internal.profile limits)
    wire events

/-- Every initial typed base retains its original compressed body and declared
layout. -/
theorem TraceWire.base_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ seen entries state accepted,
      Stream.Mixed.Values.Zstd.BaseWire limits.zstd (forWidth limits.zstd.typed trace.fields.length)
        input trace.fields seen entries state accepted ∧ accepted.id = id ∧ accepted.values = values :=
  Compressed.Replacement.base_at (profile := Internal.profile limits)
    wire member

/-- Recover the active generations and original record buffers before any later
update. -/
theorem TraceWire.record_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {generations : Generations} {batch : Batch}
    (events : trace.events = earlier ++ .record generations batch :: later) :
    let snapshot := replay (initial trace.fields trace.bases) earlier
    generations = snapshot.generations ∧
      ∃ rows state accepted,
        Stream.Mixed.Values.Zstd.RecordWire limits.zstd (forWidth limits.zstd.typed trace.fields.length)
          input trace.fields snapshot.bases (rowWork trace.fields) rows state accepted ∧ accepted.batch = batch :=
  Compressed.Replacement.record_at (profile := Internal.profile limits)
    wire events

/-- Relate the original optional index and its validity to the exact typed cell in
the active snapshot. -/
theorem TraceWire.record_slot {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {generations : Generations} {batch : Batch}
    (events : trace.events = earlier ++ .record generations batch :: later)
    {position row : Nat} {field : Dictionary.Field} {kind : Arrow.FieldType} {index : DictionaryIndexType}
    {indices : List (Option Int)} {values : TypedColumn} {slot : Option Int}
    (fieldAt : trace.fields[position]? = some (.dictionary field kind index))
    (columnAt : batch[position]? = some (.dictionary indices values)) (selected : indices[row]? = some slot) :
    let snapshot := replay (initial trace.fields trace.bases) earlier
    generations = snapshot.generations ∧
      ∃ state size message logical charge bitmap data cells output,
        Stream.MessageWireUsing readZstdBatchMessage (forWidth limits.zstd.typed trace.fields.length)
          input state.cursor.offset size message ∧ message.kind = .record ∧
        BodyWire limits.zstd input (layoutFields trace.fields) state
          (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
          size message logical charge ∧
        (logical.drop (bufferIndex trace.fields position)).take 2 = [bitmap, data] ∧
        snapshot.bases.lookup field.id = some ⟨kind, cells⟩ ∧
        IndexCellWireWith index.signed index.width bitmap.bytes data.bytes row slot ∧
        values.cells[row]? = some output ∧ Mixed.Signed.referenceCell cells slot = some output :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.record_slot_using wire events fieldAt columnAt selected

/-- Later events leave the earlier dictionary observation and generation tags
unchanged for the same prefix and original slots. -/
theorem TraceWire.dictionary_stable {limits : Limits} {input other : KBytes} {first second : Trace}
    (before : TraceWire limits input first) (after : TraceWire limits other second)
    {earlier leftSuffix rightSuffix : List Event} {leftGen rightGen : Generations} {left right : Batch}
    (leftRecord : first.events = earlier ++ .record leftGen left :: leftSuffix)
    (rightRecord : second.events = earlier ++ .record rightGen right :: rightSuffix)
    (fields : first.fields = second.fields) (bases : first.bases = second.bases)
    {position : Nat} {field : Dictionary.Field} {kind : Arrow.FieldType} {index : DictionaryIndexType}
    {indices : List (Option Int)} {leftValues rightValues : TypedColumn}
    (fieldAt : first.fields[position]? = some (.dictionary field kind index))
    (leftColumn : left[position]? = some (.dictionary indices leftValues))
    (rightColumn : right[position]? = some (.dictionary indices rightValues)) :
    leftGen = rightGen ∧ leftValues = rightValues :=
  Compressed.Replacement.dictionary_stable (profile := Internal.profile limits)
    before after leftRecord rightRecord fields bases fieldAt leftColumn rightColumn

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement
