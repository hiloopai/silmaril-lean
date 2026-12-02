module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Defs
import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Thms
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Formats.Compression.Lz4Frame.Multi.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.BodyCompression (payload payloadSpan)
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame (Plan PreparedWire)
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Internal

private theorem bind_ok {ε α β : Type} {input : Except ε α} {next : α → Except ε β} {out : β}
    (success : (input >>= next) = .ok out) : ∃ value, input = .ok value ∧ next value = .ok out := by
  cases input with
  | error => contradiction
  | ok value => exact ⟨value, rfl, success⟩

private theorem mapError_ok {ε δ α : Type} {input : Except ε α} {wrap : ε → δ} {out : α}
    (success : input.mapError wrap = .ok out) : input = .ok out := by
  cases input <;> cases success
  rfl

private theorem expandOne_sound {limits : BodyCompression.Lz4Frame.Limits} {body : KBytes}
    {index : Nat} {available : Quota} {plan : Plan} {buffer : Expanded}
    (source : body.wf = true)
    (extent : plan.wire.offset + plan.wire.length ≤ body.len)
    (encoding : plan.lengthPrefix.Wire body plan.wire)
    (success : expandOne limits body index available plan = .ok buffer) :
    buffer.plan = plan ∧ BufferWire limits body buffer ∧
      buffer.charge.blocks ≤ available.blocks ∧ buffer.charge.work ≤ available.work := by
  unfold expandOne at success
  dsimp only at success
  split at success
  · contradiction
  rename_i workFits
  obtain ⟨wire, mode⟩ := plan
  cases mode with
  | empty =>
    cases success
    exact ⟨rfl, ⟨encoding, rfl, rfl, rfl, rfl⟩, Nat.zero_le _, by simp [Expanded.charge, Plan.compressedLength,
      Plan.expandedLength]⟩
  | literal =>
    cases success
    have p : wire.offset + 8 + (wire.length - 8) ≤ body.len := by
      have enough : 8 ≤ wire.length := encoding.1
      change wire.offset + wire.length ≤ body.len at extent
      omega
    refine ⟨rfl, ⟨encoding, KBytes.wf_slice _ _ _ source p, KBytes.len_slice _ _ _,
      rfl, KBytes.toList_slice _ _ _ source p⟩, Nat.zero_le _, ?_⟩
    simpa [Expanded.charge] using Nat.le_of_not_gt workFits
  | compressed size =>
    have p : wire.offset + 8 + (wire.length - 8) ≤ body.len := by
      have enough : 8 ≤ wire.length := encoding.1
      change wire.offset + wire.length ≤ body.len at extent
      omega
    obtain ⟨result, decoded, success⟩ := bind_ok success
    obtain ⟨count, bytes⟩ := result
    cases success
    have frame := Silmaril.Formats.Compression.Lz4Frame.Multi.decodeCounted_sound (mapError_ok decoded)
    obtain ⟨wf, exactBytes⟩ := BodyCompression.Internal.pack_sound bytes
    rw [payload, payloadSpan, KBytes.toList_slice _ _ _ source p] at frame
    refine ⟨rfl, ⟨encoding, wf, ?_, available, ?_⟩, frame.blocks, frame.work⟩
    · rw [← KBytes.length_toList _ wf, exactBytes]
      exact frame.outputLength
    · simpa only [exactBytes] using frame

private theorem expand_sound {limits : BodyCompression.Lz4Frame.Limits} {body : KBytes}
    {plans : List Plan} {buffers : List Expanded} {index : Nat} {available : Quota}
    (source : body.wf = true)
    (valid : ∀ plan ∈ plans, plan.wire.offset + plan.wire.length ≤ body.len ∧
      plan.lengthPrefix.Wire body plan.wire)
    (success : expand limits body index available plans = .ok buffers) :
    buffers.map Expanded.plan = plans ∧
      (∀ buffer ∈ buffers, BufferWire limits body buffer) ∧
      (totalCharge buffers).blocks ≤ available.blocks ∧ (totalCharge buffers).work ≤ available.work := by
  induction plans generalizing index available buffers with
  | nil => cases success; simp [totalCharge]
  | cons plan tail ih =>
    rw [expand] at success
    obtain ⟨buffer, first, success⟩ := bind_ok success
    obtain ⟨rest, later, success⟩ := bind_ok success
    cases success
    obtain ⟨extent, encoding⟩ := valid plan (by simp)
    obtain ⟨planEq, checked, firstBlocks, firstWork⟩ := expandOne_sound source extent encoding first
    obtain ⟨plansEq, restOk, restBlocks, restWork⟩ :=
      ih (fun p member => valid p (List.mem_cons_of_mem _ member)) later
    refine ⟨by simp [planEq, plansEq], ?_, ?_, ?_⟩
    · intro selected member
      rcases List.mem_cons.mp member with rfl | member
      · exact checked
      · exact restOk selected member
    · simp only [Quota.remaining, totalCharge, List.map_cons, List.sum_cons] at restBlocks ⊢
      omega
    · simp only [Quota.remaining, totalCharge, List.map_cons, List.sum_cons] at restWork ⊢
      omega

theorem readBody_sound {limits : BodyCompression.Lz4Frame.Multi.Limits} {declared : Nat} {body : KBytes} {wires : List Buffer}
    {buffers : List Expanded} (success : BodyCompression.Lz4Frame.Multi.readBody limits declared body wires = .ok buffers) :
    BodyWire limits declared body wires buffers := by
  unfold BodyCompression.Lz4Frame.Multi.readBody at success
  obtain ⟨plans, prepared, decoded⟩ := bind_ok success
  have physical := BodyCompression.Lz4Frame.Internal.prepare_sound (mapError_ok prepared)
  have valid : ∀ plan ∈ plans, plan.wire.offset + plan.wire.length ≤ body.len ∧
      plan.lengthPrefix.Wire body plan.wire := by
    intro plan member
    have inWires : plan.wire ∈ wires := physical.descriptors ▸ List.mem_map_of_mem member
    exact ⟨(BuffersFit.mem_fits physical.layout inWires).2.2, (physical.exact plan member).1⟩
  obtain ⟨plansEq, exactBuffers, blocks, work⟩ := expand_sound physical.source valid decoded
  exact ⟨plansEq.symm ▸ physical, exactBuffers, blocks, work⟩

theorem buffer_at {limits : BodyCompression.Lz4Frame.Multi.Limits} {declared : Nat} {body : KBytes} {wires : List Buffer}
    {buffers : List Expanded} (checked : BodyWire limits declared body wires buffers)
    {index : Nat} {wire : Buffer} (selected : wires[index]? = some wire) :
    ∃ buffer, buffers[index]? = some buffer ∧ buffer.plan.wire = wire ∧
      BufferWire limits.body body buffer ∧
      let physical := body.slice wire.offset wire.length
      physical.len = wire.length ∧ physical.toList = (body.toList.drop wire.offset).take wire.length := by
  have fits := BuffersFit.mem_fits checked.physical.layout (List.mem_of_getElem? selected)
  rw [← checked.physical.descriptors, List.map_map, List.getElem?_map] at selected
  cases found : buffers[index]? with
  | none => simp [found] at selected
  | some buffer =>
    simp only [found, Option.map_some, Option.some.injEq, Function.comp_apply] at selected
    exact ⟨buffer, rfl, selected, checked.exact buffer (List.mem_of_getElem? found),
      KBytes.len_slice _ _ _, KBytes.toList_slice _ _ _ checked.physical.source fits.2.2⟩

end Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi
