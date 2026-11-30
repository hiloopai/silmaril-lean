module

public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Thms
import Silmaril.Formats.Parquet.Plain.Thms
import Batteries.Data.List.Lemmas

@[expose] public section

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Batch.Semantics

open Silmaril.Formats.Arrow (Buffer FieldNode)
open Silmaril.Formats.Arrow.RecursiveSchema (Field Schema IpcKind LogicalKind)
open Silmaril.Formats.Arrow.RecursiveSchema.Batch hiding Error PayloadWire PayloadWireFor readFirst readFirstFor
open Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics
open Silmaril.Formats.Parquet
open Silmaril.Formats.Arrow.Body (sliceBuffer validAt offsetAt)

private theorem bind_ok {α β ε : Type} {input : Except ε α} {next : α → Except ε β} {out : β}
    (read : (input >>= next) = .ok out) : ∃ value, input = .ok value ∧ next value = .ok out := by
  cases input with
  | error => contradiction
  | ok value => exact ⟨value, rfl, read⟩

private theorem readPresence_wire {body : KBytes} {index : Nat} {node : FieldNode}
    {buffer : Buffer} {nullable : Bool} {visible : Array Bool} {presence : Presence}
    (read : readPresence body index node buffer nullable visible = .ok presence) :
    PresenceWire body node buffer nullable visible presence := by
  unfold readPresence at read
  split at read
  · contradiction
  · rename_i size
    obtain ⟨bits, decoded, read⟩ := bind_ok read
    dsimp only at read
    split at read
    · contradiction
    · rename_i count
      split at read
      · contradiction
      · rename_i check
        cases Except.ok.inj read
        have same : List.Forall₂ (fun slot bit =>
            validAt (sliceBuffer body buffer) slot = some bit) (List.range node.length) bits :=
          (List.mapM_eq_ok_iff_forall₂.mp decoded).imp fun slot bit readBit => by
            cases word : validAt (sliceBuffer body buffer) slot <;> simp [word] at readBit ⊢
            exact readBit
        exact ⟨rfl, Decidable.of_not_not size, by simpa using same,
          Decidable.of_not_not count, check⟩

private theorem signedWords_wire {α : Type} {width length : Nat} {bytes : KBytes}
    {value : List UInt8 → α} {words : List α}
    (read : Plain.decodeFixedWidth width length value ⟨bytes.toByteArray⟩ = .ok words) :
    SignedWords width length value bytes words := by
  obtain ⟨_, witness, original, count, sized, decoded⟩ := Plain.decodeFixedWidth_ok_iff.mp read
  exact ⟨witness, original, count, sized, decoded⟩

theorem readPayload_wire {body : KBytes} {index length : Nat}
    {kind : LogicalKind} {buffer : Option Buffer} {payload : Payload}
    (read : readPayloadFor body index length kind buffer = .ok payload) :
    PayloadWireFor body length kind buffer payload := by
  cases kind with
  | boolean =>
    cases buffer with
    | none => contradiction
    | some buffer =>
      cases decoded : Plain.decodeBoolean length ⟨(sliceBuffer body buffer).toByteArray⟩ with
      | error cause => simp [readPayloadFor, decoded, Except.map, Except.mapError] at read
      | ok bits =>
        simp [readPayloadFor, decoded, Except.map, Except.mapError] at read
        subst payload
        apply Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics.PayloadWireFor.boolean
        obtain ⟨span, count, original⟩ := Plain.decodeBoolean_ok_iff.mp decoded
        exact ⟨by simpa [Silmaril.Formats.Bytes.length, KBytes.toByteArray, ByteArray.size, Plain.booleanByteCount] using span, count, original⟩
  | wire kind =>
    cases kind <;> cases buffer <;> simp only [readPayloadFor] at read
    any_goals contradiction
    · rename_i buffer
      cases decoded : Plain.decodeInt32 length ⟨(sliceBuffer body buffer).toByteArray⟩ with
      | error cause => simp [decoded, Except.map, Except.mapError] at read
      | ok words =>
        simp [decoded, Except.map, Except.mapError] at read
        subst payload
        exact .int32 (signedWords_wire decoded)
    · rename_i buffer
      cases decoded : Plain.decodeInt64 length ⟨(sliceBuffer body buffer).toByteArray⟩ with
      | error cause => simp [decoded, Except.map, Except.mapError] at read
      | ok words =>
        simp [decoded, Except.map, Except.mapError] at read
        subst payload
        exact .int64 (signedWords_wire decoded)
    · cases Except.ok.inj read
      exact .struct
    · obtain ⟨offsets, decoded, read⟩ := bind_ok read
      cases Except.ok.inj read
      apply PayloadWireFor.list
      simpa using (List.mapM_eq_ok_iff_forall₂.mp decoded).imp (fun slot value readOffset => by
        cases word : offsetAt (sliceBuffer body ‹Buffer›) slot <;> simp [word] at readOffset ⊢
        exact readOffset)

private theorem decodeColumns_wire {K L P ε : Type} {body : KBytes} {visible : Array Bool}
    {payloadWire : FieldNode → K → L → Presence → P → Prop}
    {visibility : Presence → P → Array Bool} {shape : Nat → ε}
    {readColumn : Nat → Field K → FieldLayout L → Except ε (Column P × Nat)}
    (columnLaw : ∀ {index field layout column next},
      readColumn index field layout = .ok (column, next) →
      ColumnWireWith body payloadWire visibility visible field layout column)
    {index fields layouts columns next}
    (read : decodeColumnsWith shape readColumn index fields layouts = .ok (columns, next)) :
    ColumnsWireWith body payloadWire visibility visible fields layouts columns := by
  induction fields generalizing index layouts columns next with
  | nil =>
    cases layouts <;> simp [decodeColumnsWith] at read
    obtain ⟨rfl, _⟩ := read
    exact .nil
  | cons field fields ih =>
    cases layouts with
    | nil => simp [decodeColumnsWith] at read
    | cons layout layouts =>
      simp only [decodeColumnsWith] at read
      obtain ⟨⟨column, afterColumn⟩, first, read⟩ := bind_ok read
      obtain ⟨⟨tail, afterTail⟩, rest, read⟩ := bind_ok read
      cases Except.ok.inj read
      exact .cons (columnLaw first) (ih rest)

private theorem decodeColumn_wire {K L P ε : Type} {body : KBytes}
    {decoder : Decoder K L P ε} {depth : Nat} {visible : Array Bool}
    {payloadWire : FieldNode → K → L → Presence → P → Prop}
    (payloadLaw : ∀ {index node kind buffer presence payload},
      decoder.readPayload body index node kind buffer presence = .ok payload →
      payloadWire node kind buffer presence payload)
    {field : Field K} {index layout column next}
    (read : decodeColumnWith decoder body depth visible index field layout = .ok (column, next)) :
    ColumnWireWith body payloadWire decoder.childVisibility visible field layout column := by
  induction depth generalizing visible index field layout column next with
  | zero => simp [decodeColumnWith] at read
  | succ depth ih =>
    obtain ⟨name, nullable, kind, fields⟩ := field
    obtain ⟨node, bitmap, buffer, layouts⟩ := layout
    simp only [decodeColumnWith] at read
    obtain ⟨presence, withError, read⟩ := bind_ok read
    have presenceRead : readPresence body index node bitmap nullable visible = .ok presence := by
      cases h : readPresence body index node bitmap nullable visible with
      | error => simp [Except.mapError, h] at withError
      | ok => simpa [Except.mapError, h] using withError
    obtain ⟨payload, readPayload, read⟩ := bind_ok read
    obtain ⟨⟨children, afterChildren⟩, readChildren, read⟩ := bind_ok read
    cases Except.ok.inj read
    exact .node (readPresence_wire presenceRead) (payloadLaw readPayload)
      (decodeColumns_wire (fun h => ih h) readChildren)

theorem decodeWith_wire {K P ε : Type} [LayoutKind K] {limits : Limits} {schema : Schema K}
    {input : KBytes} {offset : Nat} {frame : Frame limits schema input offset}
    {decoder : Decoder K (LayoutKind.Payload (K := K)) P ε}
    {payloadWire : FieldNode → K → LayoutKind.Payload (K := K) → Presence → P → Prop}
    (payloadLaw : ∀ {index node kind buffer presence payload},
      decoder.readPayload frame.body index node kind buffer presence = .ok payload →
      payloadWire node kind buffer presence payload)
    {observed : Observation P} (read : decodeWith decoder frame = .ok observed) :
    observed.rowCount = frame.header.rowCount ∧
    ColumnsWireWith frame.body payloadWire decoder.childVisibility
      (Array.replicate frame.header.rowCount true) schema.fields
      frame.layout.fields.layouts observed.columns := by
  unfold decodeWith at read
  obtain ⟨⟨columns, _⟩, decoded, read⟩ := bind_ok read
  cases Except.ok.inj read
  exact ⟨rfl, decodeColumns_wire (decodeColumn_wire payloadLaw) decoded⟩

private theorem payload_buffer {carrier : Carrier} {cursor : Cursor} {node : FieldNode}
    {kind payload length next} (wire : Formats.Arrow.RecursiveSchema.Batch.PayloadWireFor carrier cursor node kind payload length next)
    {buffer : Buffer} (member : buffer ∈ payload.toList) :
    BufferWire carrier cursor buffer := by
  cases wire with
  | struct => simp at member
  | values _ selected _ =>
    simp at member
    subst buffer
    exact selected
  | boolean selected _ =>
    simp at member
    subst buffer
    exact selected
  | offsets selected _ _ =>
    simp at member
    subst buffer
    exact selected

theorem decode_wire {K : Type} [IpcKind K] {limits : Limits} {schema : Schema K} {input : KBytes} {offset : Nat}
    {frame : Frame limits schema input offset} {observed : Observation}
    (read : decode frame = .ok observed) : ObservationWire frame observed := by
  obtain ⟨count, columns⟩ := decodeWith_wire (payloadWire := standardPayloadWire frame.body)
    (decoder := standardDecoder K) (fun h => readPayload_wire h) read
  refine ⟨frame.wire, count, columns, ?_⟩
  intro buffer member
  change buffer ∈ frame.layout.fields.layouts.flatMap (FieldLayout.buffers Option.toList) at member
  obtain ⟨cursor, wire⟩ := FieldsWire.buffers (K := K)
    (own := @Option.toList Buffer) (fun h _ mem => ⟨_, payload_buffer h mem⟩)
    frame.layout.fields.wire buffer member
  exact (frame.region_exact wire).2.2

theorem readFirstFor_wire {K : Type} [IpcKind K] {limits : Limits} {input : KBytes} {first : First limits input K}
    {observed : Observation} (read : readFirstFor K limits input = .ok (first, observed)) :
    ObservationWire first.batch observed := by
  simp only [readFirstFor, bind, Except.bind] at read
  cases checked : Formats.Arrow.RecursiveSchema.Batch.readFirstFor K limits input with
  | error cause => simp [Except.mapError, checked] at read
  | ok layout =>
    simp only [Except.mapError, checked] at read
    cases decoded : decode layout.batch with
    | error cause => simp [decoded] at read
    | ok value =>
      simp [decoded, pure, Except.pure] at read
      obtain ⟨rfl, rfl⟩ := read
      exact decode_wire decoded

theorem required_at {body : KBytes} {node : FieldNode} {buffer : Buffer}
    {visible : Array Bool} {presence : Presence} {index : Nat}
    (wire : PresenceWire body node buffer false visible presence)
    (slot : index < node.length) (reached : presence.visible[index]? = some true) :
    presence.valid[index]? = some true := by
  have size : presence.valid.size = node.length := by
    simpa using wire.fromBitmap.length_eq.symm
  have validSlot : index < presence.valid.size := by omega
  have none := wire.required
  simp only [requiredNull, Bool.false_eq_true, ite_false] at none
  have checked := List.find?_eq_none.mp none index (List.mem_range.mpr validSlot)
  rw [reached] at checked
  rw [Array.getElem?_eq_getElem validSlot] at checked ⊢
  cases bit : presence.valid[index] <;> simp_all

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Batch.Semantics
