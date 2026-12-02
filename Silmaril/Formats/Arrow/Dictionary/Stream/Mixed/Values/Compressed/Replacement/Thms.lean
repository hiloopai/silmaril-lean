module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement

open Values (Batch TypedColumn rowWork bufferIndex)
open Values.Replacement (Event Generations replay initial)
open Compressed.Internal (layoutFields)
open Many.Internal (forWidth recordFrameWork)
open Many.Delta.Internal (Cursor)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Internal (State)
open Mixed.Signed (IndexCellWireWith)

variable {σ β ε τ ρ : Type} {profile : Profile σ β ε τ ρ} {spec : Compressed.WireSpec σ β}

theorem read_wire {input : KBytes} {trace : Trace ε}
    (sound : Compressed.ExpandSound profile.codec.profile spec) (success : Compressed.Replacement.read profile input = .ok trace) : TraceWire profile spec input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.read_wire sound success

theorem tail_end {ipc : Stream.Limits} {input : KBytes} {advertised : Bool}
    {fields : List MixedValueField} {start : Cursor (State ρ fields)} {events : List Event} {stop : Termination ε}
    (wire : TailWire profile spec ipc input advertised start events stop) :
    ∃ (last : Cursor (State ρ fields)), last.bindings.active.snapshot = replay start.bindings.active.snapshot events ∧
      EndAt profile ipc input advertised last stop :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.tail_end wire

theorem event_at {input : KBytes} {trace : Trace ε}
    (wire : TraceWire profile spec input trace) {earlier later : List Event} {event : Event}
    (events : trace.events = earlier ++ event :: later) :
    ∃ (before after : Cursor (State ρ trace.fields)),
      before.bindings.active.snapshot = replay (initial trace.fields trace.bases) earlier ∧
      EventWire profile spec (forWidth profile.lifecycle.many trace.fields.length) input trace.advertised before event after :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.event_at wire events

theorem base_at {input : KBytes} {trace : Trace ε}
    (wire : TraceWire profile spec input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ seen entries state accepted,
      Compressed.BaseWire profile.codec.profile spec (forWidth profile.lifecycle.many trace.fields.length)
        input trace.fields seen entries state accepted ∧ accepted.id = id ∧ accepted.values = values :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.base_at wire member

theorem record_at {input : KBytes} {trace : Trace ε}
    (wire : TraceWire profile spec input trace) {earlier later : List Event} {generations : Generations} {batch : Batch}
    (events : trace.events = earlier ++ .record generations batch :: later) :
    let snapshot := replay (initial trace.fields trace.bases) earlier
    generations = snapshot.generations ∧
      ∃ rows state accepted,
        Compressed.RecordWire profile.codec.profile spec (forWidth profile.lifecycle.many trace.fields.length)
          input trace.fields snapshot.bases (rowWork trace.fields) rows state accepted ∧ accepted.batch = batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.record_at wire events

theorem record_slot {input : KBytes} {trace : Trace ε}
    (wire : TraceWire profile spec input trace) {earlier later : List Event} {generations : Generations} {batch : Batch}
    (events : trace.events = earlier ++ .record generations batch :: later)
    {position row : Nat} {field : Dictionary.Field} {kind : Arrow.FieldType} {index : DictionaryIndexType}
    {indices : List (Option Int)} {values : TypedColumn} {slot : Option Int}
    (fieldAt : trace.fields[position]? = some (.dictionary field kind index))
    (columnAt : batch[position]? = some (.dictionary indices values)) (selected : indices[row]? = some slot) :
    let snapshot := replay (initial trace.fields trace.bases) earlier
    generations = snapshot.generations ∧
      ∃ state size message logical bitmap data cells output,
        Stream.MessageWireUsing profile.codec.profile.parse (forWidth profile.lifecycle.many trace.fields.length)
          input (profile.codec.profile.cursor state).offset size message ∧ message.kind = .record ∧
        spec.body input (layoutFields trace.fields) state
          (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
          size message logical ∧
        (logical.drop (bufferIndex trace.fields position)).take 2 = [bitmap, data] ∧
        snapshot.bases.lookup field.id = some ⟨kind, cells⟩ ∧
        IndexCellWireWith index.signed index.width (profile.codec.profile.bytes bitmap) (profile.codec.profile.bytes data) row slot ∧
        values.cells[row]? = some output ∧ Mixed.Signed.referenceCell cells slot = some output :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.record_slot wire events fieldAt columnAt selected

theorem dictionary_stable {input other : KBytes} {first second : Trace ε}
    (before : TraceWire profile spec input first) (after : TraceWire profile spec other second)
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
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.dictionary_stable before after leftRecord rightRecord fields bases fieldAt leftColumn rightColumn

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement
