module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Internal

open Values (TypedColumn baseField)

theorem read_dictionary_wire {σ β ε τ ρ : Type} {codec : Codec σ β ε τ ρ}
    {spec : Compressed.WireSpec σ β} {frameLimits : Stream.Limits} {input : KBytes}
    {kind : Arrow.FieldType} {state next : σ} {work size : Nat} {message : BatchMessage}
    {values : TypedColumn} (sound : Compressed.ExpandSound codec.profile spec) (wf : input.wf = true)
    (decoded : readDictionary codec frameLimits input kind state work size message = .ok (values, next)) :
    ∃ logical, (spec.body input [baseField kind] state work size message logical ∧
      spec.next input [baseField kind] state work size message logical next) ∧
      values.kind = kind ∧ Compressed.BaseColumnWire codec.profile.bytes kind
        message.metadata.nodes logical values.cells :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.read_dictionary_wire sound wf decoded

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Internal


namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta

open Stream.Mixed.Values (Batch TypedColumn rowWork bufferIndex ColumnsWireUsing)
open Stream.Mixed.Values.Delta (Event replay)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Internal (ActiveState)
open Many.Internal (forWidth recordFrameWork)
open Many.Delta.Internal (Cursor)
open Compressed.Internal (layoutFields)
open Stream.Mixed.Signed (IndexCellWireWith)

variable {σ β ε τ ρ : Type} {spec : Compressed.WireSpec σ β}

theorem read_wire {limits : Limits σ β ε τ ρ} {input : KBytes} {trace : Trace ε}
    (sound : Stream.Mixed.Values.Compressed.ExpandSound limits.codec.profile spec)
    (success : Stream.Mixed.Values.Compressed.Delta.read limits input = .ok trace) : TraceWire limits spec input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.read_wire sound success

theorem event_at {limits : Limits σ β ε τ ρ} {input : KBytes} {trace : Trace ε}
    (wire : TraceWire limits spec input trace) {earlier later : List Event} {event : Event}
    (events : trace.events = earlier ++ event :: later) :
    ∃ (before after : Cursor (ActiveState ρ trace.fields)),
      before.bindings.active.bases = replay trace.bases earlier ∧
      EventWire limits.codec spec (forWidth limits.typed trace.fields.length) input before event after :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.event_at wire events

theorem base_at {limits : Limits σ β ε τ ρ} {input : KBytes} {trace : Trace ε}
    (wire : TraceWire limits spec input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ seen entries state accepted,
      Stream.Mixed.Values.Compressed.BaseWire limits.codec.profile spec (forWidth limits.typed trace.fields.length)
        input trace.fields seen entries state accepted ∧ accepted.id = id ∧ accepted.values = values :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.base_at wire member

theorem record_preserved {limits : Limits σ β ε τ ρ} {input : KBytes} {trace : Trace ε}
    (wire : TraceWire limits spec input trace) {earlier later : List Event} {batch : Batch}
    (events : trace.events = earlier ++ .record batch :: later) :
    ∃ (state : σ) (size : Nat) (message : BatchMessage)
        (logical : List β),
      Stream.MessageWireUsing limits.codec.profile.parse (forWidth limits.typed trace.fields.length)
        input (limits.codec.profile.cursor state).offset size message ∧ message.kind = .record ∧
      spec.body input (layoutFields trace.fields) state
        (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
        size message logical ∧
      ColumnsWireUsing (replay trace.bases earlier) limits.codec.profile.bytes trace.fields
        message.metadata.nodes logical batch ∧
      ColumnsWireUsing (replay trace.bases trace.events) limits.codec.profile.bytes trace.fields
        message.metadata.nodes logical batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.record_preserved wire events

theorem record_slot {limits : Limits σ β ε τ ρ} {input : KBytes} {trace : Trace ε}
    (wire : TraceWire limits spec input trace) {earlier later : List Event} {batch : Batch}
    (events : trace.events = earlier ++ .record batch :: later)
    {position row : Nat} {field : Silmaril.Formats.Arrow.Dictionary.Field} {kind : Silmaril.Formats.Arrow.FieldType} {index : DictionaryIndexType}
    {indices : List (Option Int)} {values : TypedColumn} {slot : Option Int}
    (fieldAt : trace.fields[position]? = some (.dictionary field kind index))
    (columnAt : batch[position]? = some (.dictionary indices values))
    (selected : indices[row]? = some slot) :
    ∃ (state : σ) (size : Nat) (message : BatchMessage)
        (logical : List β)
        (bitmap data : β) (cells : Silmaril.Formats.Arrow.Column) (output : Option Silmaril.Formats.Arrow.Value),
      Stream.MessageWireUsing limits.codec.profile.parse (forWidth limits.typed trace.fields.length)
        input (limits.codec.profile.cursor state).offset size message ∧
      spec.body input (layoutFields trace.fields) state
        (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
        size message logical ∧
      (logical.drop (bufferIndex trace.fields position)).take 2 = [bitmap, data] ∧
      (replay trace.bases earlier).lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith index.signed index.width (limits.codec.profile.bytes bitmap) (limits.codec.profile.bytes data) row slot ∧
      values.cells[row]? = some output ∧ Stream.Mixed.Signed.referenceCell cells slot = some output :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.record_slot wire events fieldAt columnAt selected

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta
