module

public import Silmaril.Formats.Arrow.BodyCompression.Defs
import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Thms
import Init.Omega

public section

/-! For one body and one descriptor, a BUFFER/ZSTD expanded buffer is
determined: its encoding (empty, `-1` passthrough, or an announced size) and
its logical bytes. A Zstd payload must be one dictionary-free Huffman frame,
which is determinate by `CheckedFrame.Huffman.FrameWire.unique`. -/

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.Unique

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.BodyCompression

theorem encoding_unique {body : KBytes} {wire : Buffer} {encoding encoding' : Encoding}
    (wire₁ : EncodingWire body wire encoding) (wire₂ : EncodingWire body wire encoding') :
    encoding = encoding' := by
  cases encoding <;> cases encoding' <;>
    simp only [EncodingWire, LengthPrefix.Wire] at wire₁ wire₂
  all_goals first
    | rfl
    | omega
    | (have h := wire₁.2; rw [wire₂.2.2] at h; simp only [Option.some.injEq] at h
       have := wire₂.2.1; omega)
    | (have h := wire₁.2.2; rw [wire₂.2] at h; simp only [Option.some.injEq] at h
       have := wire₁.2.1; omega)
    | (have h := wire₁.2.2; rw [wire₂.2.2] at h; simp only [Option.some.injEq] at h; rw [h])

/-- For one body and descriptor, the plan and the logical bytes (by
contents) are determined. -/
theorem bufferWire_unique {limits : BodyCompression.Limits} {body : KBytes}
    {buffer buffer' : ExpandedBuffer}
    (wire : BufferWire limits body buffer) (wire' : BufferWire limits body buffer')
    (descriptor : buffer.plan.wire = buffer'.plan.wire) :
    buffer.plan = buffer'.plan ∧ buffer.bytes.toList = buffer'.bytes.toList := by
  obtain ⟨⟨w, encoding⟩, bytes⟩ := buffer
  obtain ⟨⟨w', encoding'⟩, bytes'⟩ := buffer'
  simp only at descriptor
  subst descriptor
  obtain ⟨encoded, _, _, content⟩ := wire
  obtain ⟨encoded', _, _, content'⟩ := wire'
  have encodings := encoding_unique encoded encoded'
  subst encodings
  refine ⟨rfl, ?_⟩
  cases encoding with
  | empty => exact content.trans content'.symm
  | literal => exact content.trans content'.symm
  | zstd declared =>
    obtain ⟨header, frame, _⟩ := content
    obtain ⟨header', frame', _⟩ := content'
    exact (Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.FrameWire.unique frame frame').1

theorem buffers_unique {limits : BodyCompression.Limits} {body : KBytes} :
    ∀ {buffers buffers' : List ExpandedBuffer},
      buffers.map (·.plan.wire) = buffers'.map (·.plan.wire) →
      (∀ buffer ∈ buffers, BufferWire limits body buffer) →
      (∀ buffer ∈ buffers', BufferWire limits body buffer) →
      buffers.map (·.plan) = buffers'.map (·.plan) ∧
        buffers.map (·.bytes.toList) = buffers'.map (·.bytes.toList)
  | [], [], _, _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, wires, _, _ => by simp at wires
  | _ :: _, [], wires, _, _ => by simp at wires
  | buffer :: buffers, buffer' :: buffers', wires, wire, wire' => by
    simp only [List.map_cons, List.cons.injEq] at wires ⊢
    obtain ⟨plan, bytes⟩ := bufferWire_unique (wire buffer List.mem_cons_self)
      (wire' buffer' List.mem_cons_self) wires.1
    obtain ⟨plans, contents⟩ := buffers_unique wires.2
      (fun b m => wire b (List.mem_cons_of_mem _ m)) (fun b m => wire' b (List.mem_cons_of_mem _ m))
    exact ⟨⟨plan, plans⟩, ⟨bytes, contents⟩⟩

end Silmaril.Proofs.Formats.Arrow.BodyCompression.Unique
