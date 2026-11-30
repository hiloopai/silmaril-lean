module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Thms
import Silmaril.Formats.Arrow.Binary.Thms
import Silmaril.Prelude.Bytes.Thms
import Batteries.Data.List.Lemmas

@[expose] public section

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Batch

open Silmaril.Formats.Arrow (Buffer FieldNode)
open Silmaril.Formats.Arrow.RecursiveSchema.Binary (Kind Schema)
open Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch
open Silmaril.Formats.Arrow.RecursiveSchema.Batch (Carrier Cursor BufferWire FieldsWire FieldLayout)
open Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics (Presence)

open Silmaril.Formats

private theorem slot_wire {buffers : Arrow.Binary.Buffers} {presence : Presence} {slot : Nat}
    {value : Option KBytes} (read : readSlot buffers presence slot = .ok value) :
    SlotWire buffers presence slot value := by
  unfold readSlot at read
  cases original : Arrow.Binary.Offsets.readWindow .i32 buffers slot with
  | error cause => simp [original, bind, Except.bind] at read
  | ok window =>
    obtain ⟨lo, hi⟩ := window
    obtain ⟨lower, upper, ordered⟩ := Arrow.Binary.Offsets.readWindow_sound original
    simp only [original, bind, Except.bind] at read
    refine ⟨lo, hi, lower, upper, ordered, ?_⟩
    split at read <;> simp_all [pure, Except.pure]

private theorem binary_wire {body : KBytes} {node : FieldNode} {offsets data : Buffer}
    {presence : Presence} {values : List (Option KBytes)}
    (read : readBinary body node offsets data presence = .ok values) :
    BinaryWire body node offsets data presence values := by
  unfold readBinary at read
  split at read
  · rename_i omitted
    cases read
    exact ⟨.inl omitted, by simp [omitted.1]⟩
  · cases initial : Arrow.Binary.readOffset (binaryBuffers body offsets data) 0 with
    | error cause => simp [initial, bind, Except.bind] at read
    | ok offset =>
      simp only [initial, bind, Except.bind] at read
      exact ⟨.inr ⟨offset, Arrow.Binary.readOffset_sound initial⟩,
        (List.mapM_eq_ok_iff_forall₂.mp read).imp (fun _ _ => slot_wire)⟩

theorem value_at {body : KBytes} {node : FieldNode} {offsets data : Buffer}
    {presence : Presence} {values : List (Option KBytes)}
    (wire : BinaryWire body node offsets data presence values)
    {slot : Nat} (inRange : slot < node.length) :
    ∃ value, values[slot]? = some value ∧
      SlotWire (binaryBuffers body offsets data) presence slot value := by
  have count : values.length = node.length := by
    simpa using wire.2.length_eq.symm
  have bound : slot < values.length := by omega
  refine ⟨values[slot], List.getElem?_eq_getElem bound, ?_⟩
  have checked := wire.2.get (i := slot) (by simpa using inRange) bound
  simpa using checked

private theorem payload_wire {body : KBytes} {index : Nat} {node : FieldNode}
    {kind : Kind} {buffer : Layout.Payload} {presence : Presence} {payload : Payload}
    (read : decoder.readPayload body index node kind buffer presence = .ok payload) :
    PayloadWire body node kind presence buffer payload := by
  cases selected : Layout.standardKind kind <;> cases buffer <;> simp only [decoder, selected] at read
  any_goals contradiction
  · rename_i offsets data
    cases decoded : readBinary body node offsets data presence <;>
      simp [decoded, Except.map, Except.mapError] at read
    subst payload
    exact .binary selected (binary_wire decoded)
  · rename_i logical buffer
    cases decoded : Formats.Arrow.RecursiveSchema.Batch.Semantics.readPayloadFor
        body index node.length logical buffer <;> simp [decoded, Except.map, Except.mapError] at read
    subst payload
    exact .standard selected (Formats.Arrow.RecursiveSchema.Batch.Semantics.readPayloadFor_wire decoded)

private theorem own_buffers {carrier : Carrier} {cursor : Cursor} {node : FieldNode}
    {kind : Kind} {payload : Layout.Payload} {length : Nat} {next : Cursor}
    (wire : Layout.PayloadWire carrier cursor node kind payload length next) :
    ∀ buffer ∈ payload.buffers, ∃ position, BufferWire carrier position buffer := by
  intro buffer member
  cases wire with
  | standard _ wire =>
    cases wire <;> simp [Layout.Payload.buffers] at member
    all_goals subst buffer; exact ⟨_, by assumption⟩
  | binary offsets data _ =>
    simp [Layout.Payload.buffers] at member
    rcases member with rfl | rfl
    · exact ⟨_, offsets⟩
    · exact ⟨_, data⟩

theorem decoded {limits : Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    {frame : Frame limits schema input offset} {observed : Observation}
    (read : Formats.Arrow.RecursiveSchema.Batch.Semantics.decodeWith decoder frame = .ok observed) :
    ObservationWire frame observed := by
  obtain ⟨count, columns⟩ := Formats.Arrow.RecursiveSchema.Batch.Semantics.decodeWith_wire
    (decoder := decoder) (payloadLaw := fun h => payload_wire h) read
  refine ⟨frame.wire, count, columns, ?_⟩
  intro buffer member
  obtain ⟨_, wire⟩ := FieldsWire.buffers (K := Kind) (own := Layout.Payload.buffers)
    own_buffers frame.layout.fields.wire buffer member
  exact (frame.region_exact wire).2.2

theorem read_frame {limits : Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    {frame : Frame limits schema input offset} {observed : Observation}
    (read : readFrame limits schema input offset = .ok (frame, observed)) :
    ObservationWire frame observed := by
  unfold readFrame decode at read
  cases checked : Formats.Arrow.RecursiveSchema.Batch.readFrame limits schema input offset with
  | error cause => simp [checked, Except.mapError, bind, Except.bind] at read
  | ok layout =>
    cases value : Formats.Arrow.RecursiveSchema.Batch.Semantics.decodeWith decoder layout <;>
      simp [checked, value, Except.mapError, bind, Except.bind, pure, Except.pure] at read
    obtain ⟨rfl, rfl⟩ := read
    exact decoded value

theorem read_first {limits : Limits} {input : KBytes}
    {first : First limits input} {observed : Observation}
    (read : readFirst limits input = .ok (first, observed)) :
    ObservationWire first.batch observed := by
  unfold readFirst decode at read
  cases checked : Formats.Arrow.RecursiveSchema.Batch.readFirstFor Kind limits input with
  | error cause => simp [checked, Except.mapError, bind, Except.bind] at read
  | ok initial =>
    cases value : Formats.Arrow.RecursiveSchema.Batch.Semantics.decodeWith decoder initial.batch <;>
      simp [checked, value, Except.mapError, bind, Except.bind, pure, Except.pure] at read
    obtain ⟨rfl, rfl⟩ := read
    exact decoded value

private theorem region_slice {limits : Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    (frame : Frame limits schema input offset) {cursor : Cursor} {buffer : Buffer}
    (wire : BufferWire frame.carrier cursor buffer) {start length : Nat}
    (bound : start + length ≤ buffer.length) :
    ((Arrow.Body.sliceBuffer frame.body buffer).slice start length).toList =
      (input.toList.drop (frame.bodyStart + buffer.offset + start)).take length := by
  have wf : (Arrow.Body.sliceBuffer frame.body buffer).wf = true :=
    KBytes.wf_slice _ _ _ frame.body_wf wire.region.2.2
  have size := (frame.region_exact wire).2.1
  rw [KBytes.toList_slice _ _ _ wf (by omega), (frame.region_exact wire).2.2,
    List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem word_absolute {limits : Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    (frame : Frame limits schema input offset) {cursor : Cursor} {buffer : Buffer}
    (wire : BufferWire frame.carrier cursor buffer) {start word : Nat}
    (read : (Arrow.Body.sliceBuffer frame.body buffer).readLE start 4 = some word) :
    start + 4 ≤ buffer.length ∧
      KBytes.leVal ((input.toList.drop (frame.bodyStart + buffer.offset + start)).take 4) = word := by
  have wf : (Arrow.Body.sliceBuffer frame.body buffer).wf = true :=
    KBytes.wf_slice _ _ _ frame.body_wf wire.region.2.2
  have size := (frame.region_exact wire).2.1
  rw [KBytes.readLE_eq _ wf, KBytes.length_toList _ wf, size] at read
  split at read
  · rename_i bound
    refine ⟨bound, ?_⟩
    rw [← region_slice frame wire bound, KBytes.toList_slice _ _ _ wf (by omega)]
    exact Option.some.inj read
  · contradiction

theorem slot_absolute {limits : Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    (frame : Frame limits schema input offset) {offsetCursor dataCursor : Cursor}
    {offsets data : Buffer} (offsetWire : BufferWire frame.carrier offsetCursor offsets)
    (dataWire : BufferWire frame.carrier dataCursor data)
    {presence : Presence} {slot : Nat} {value : Option KBytes}
    (wire : SlotWire (binaryBuffers frame.body offsets data) presence slot value) :
    ∃ lo hi,
      4 * (slot + 1) + 4 ≤ offsets.length ∧
      KBytes.leVal ((input.toList.drop (frame.bodyStart + offsets.offset + 4 * slot)).take 4) = lo ∧
      KBytes.leVal ((input.toList.drop (frame.bodyStart + offsets.offset + 4 * (slot + 1))).take 4) = hi ∧
      lo ≤ hi ∧ hi ≤ data.length ∧ hi < 2^31 ∧
      value.map KBytes.toList =
        if presence.visible[slot]? = some true ∧ presence.valid[slot]? = some true then
          some ((input.toList.drop (frame.bodyStart + data.offset + lo)).take (hi - lo)) else none := by
  obtain ⟨lo, hi, lower, upper, ordered, rfl⟩ := wire
  obtain ⟨_, loWord⟩ := word_absolute frame offsetWire lower.1
  obtain ⟨extent, hiWord⟩ := word_absolute frame offsetWire upper.1
  have within : hi ≤ data.length := by
    simpa [binaryBuffers, Arrow.Body.sliceBuffer, KBytes.len_slice] using upper.2.2
  refine ⟨lo, hi, extent, loWord, hiWord, ordered, within, upper.2.1, ?_⟩
  split
  · simp only [Option.map_some, binaryBuffers]
    rw [region_slice frame dataWire (start := lo) (length := hi - lo) (by omega)]
  · rfl

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Batch
