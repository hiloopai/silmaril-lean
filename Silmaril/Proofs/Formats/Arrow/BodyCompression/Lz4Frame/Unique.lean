module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Defs
public import Silmaril.Prelude.Bytes.Equiv.Defs
import Silmaril.Prelude.Bytes.Equiv.Thms
import Silmaril.Formats.Compression.Lz4Frame.Thms

public section

/-! Functionality of the BUFFER/LZ4_FRAME body relation: for fixed limits,
declared length and descriptors, the body bytes determine each expanded
buffer's plan and logical bytes. The bodies may be different ropes with the
same contents; the expanded buffers agree up to their bytes. -/

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Unique

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.BodyCompression
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame

/-- The signed length word determines its interpretation. -/
theorem lengthPrefix_unique {body body' : KBytes} (hb : body.wf = true) (hb' : body'.wf = true)
    (same : body ≈ body') {wire : Buffer} {mode mode' : LengthPrefix}
    (wire₁ : mode.Wire body wire) (wire₂ : mode'.Wire body' wire) : mode = mode' := by
  have word := KBytes.readLE_congr hb hb' same wire.offset 8
  cases mode with
  | empty =>
    cases mode' with
    | empty => rfl
    | literal => exact absurd wire₂.1 (by simp [LengthPrefix.Wire] at wire₁; omega)
    | compressed _ => exact absurd wire₂.1 (by simp [LengthPrefix.Wire] at wire₁; omega)
  | literal =>
    cases mode' with
    | empty => exact absurd wire₁.1 (by simp [LengthPrefix.Wire] at wire₂; omega)
    | literal => rfl
    | compressed declared =>
      have h := wire₁.2; rw [word, wire₂.2.2] at h
      have bound := wire₂.2.1
      simp only [Option.some.injEq] at h
      omega
  | compressed declared =>
    cases mode' with
    | empty => exact absurd wire₁.1 (by simp [LengthPrefix.Wire] at wire₂; omega)
    | literal =>
      have h := wire₁.2.2; rw [word, wire₂.2] at h
      have bound := wire₁.2.1
      simp only [Option.some.injEq] at h
      omega
    | compressed declared' =>
      have := wire₁.2.2; rw [word, wire₂.2.2] at this
      simp only [Option.some.injEq] at this
      rw [this]

theorem frameWire_unique {bounds : Silmaril.Formats.Compression.Lz4Frame.Bounds}
    {input out out' : List UInt8}
    (wire : Silmaril.Formats.Compression.Lz4Frame.Wire bounds input out)
    (wire' : Silmaril.Formats.Compression.Lz4Frame.Wire bounds input out') : out = out' :=
  Except.ok.inj ((Silmaril.Formats.Compression.Lz4Frame.decode_eq_ok_iff.mpr wire).symm.trans
    (Silmaril.Formats.Compression.Lz4Frame.decode_eq_ok_iff.mpr wire'))

/-- For the same descriptor, the body contents determine an expanded buffer's
plan and its logical bytes. -/
theorem bufferWire_unique {limits : Lz4Frame.Limits} {body body' : KBytes} (hb : body.wf = true)
    (hb' : body'.wf = true) (same : body ≈ body') {buffer buffer' : Expanded}
    (wire : BufferWire limits body buffer) (wire' : BufferWire limits body' buffer')
    (descriptor : buffer.plan.wire = buffer'.plan.wire) :
    buffer.plan = buffer'.plan ∧ buffer.bytes ≈ buffer'.bytes := by
  obtain ⟨⟨w, mode⟩, bytes⟩ := buffer
  obtain ⟨⟨w', mode'⟩, bytes'⟩ := buffer'
  simp only at descriptor
  subst descriptor
  obtain ⟨prefix₁, _, _, content⟩ := wire
  obtain ⟨prefix₂, _, _, content'⟩ := wire'
  have modes := lengthPrefix_unique hb hb' same prefix₁ prefix₂
  subst modes
  refine ⟨rfl, ?_⟩
  show bytes.toList = bytes'.toList
  have sourceSame : body.toList = body'.toList := same
  cases mode with
  | empty => exact content.trans content'.symm
  | literal => rw [content, content', sourceSame]
  | compressed size =>
    simp only at content content'
    rw [sourceSame] at content
    exact frameWire_unique content content'

theorem buffers_unique {limits : Lz4Frame.Limits} {body body' : KBytes} (hb : body.wf = true)
    (hb' : body'.wf = true) (same : body ≈ body') :
    ∀ {buffers buffers' : List Expanded},
      buffers.map (·.plan.wire) = buffers'.map (·.plan.wire) →
      (∀ buffer ∈ buffers, BufferWire limits body buffer) →
      (∀ buffer ∈ buffers', BufferWire limits body' buffer) →
      SameExpanded buffers buffers'
  | [], [], _, _, _ => trivial
  | [], _ :: _, wires, _, _ => by simp at wires
  | _ :: _, [], wires, _, _ => by simp at wires
  | buffer :: buffers, buffer' :: buffers', wires, wire, wire' => by
    simp only [List.map_cons, List.cons.injEq] at wires
    have head := bufferWire_unique hb hb' same (wire buffer List.mem_cons_self)
        (wire' buffer' List.mem_cons_self) wires.1
    exact ⟨head.1, head.2,
      buffers_unique hb hb' same wires.2 (fun b m => wire b (List.mem_cons_of_mem _ m))
        (fun b m => wire' b (List.mem_cons_of_mem _ m))⟩

/-- For fixed limits, declared length and descriptors, two bodies with the
same bytes have expanded buffers with the same plans and the same logical
bytes, in order. -/
theorem bodyWire_unique {limits : Lz4Frame.Limits} {declared : Nat} {body body' : KBytes}
    {wires : List Buffer} {buffers buffers' : List Expanded}
    (wire : BodyWire limits declared body wires buffers)
    (wire' : BodyWire limits declared body' wires buffers') (same : body ≈ body') :
    SameExpanded buffers buffers' :=
  buffers_unique wire.source wire'.source same (wire.descriptors.trans wire'.descriptors.symm)
    (fun buffer member => (wire.exact buffer member).1)
    (fun buffer member => (wire'.exact buffer member).1)

end Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Unique
