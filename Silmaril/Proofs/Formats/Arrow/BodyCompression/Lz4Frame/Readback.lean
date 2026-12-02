module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Defs
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Formats.Compression.Lz4Frame.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame

open Silmaril.Formats.Arrow (Buffer BuffersFit)
open Silmaril.Formats.Arrow.BodyCompression (payload payloadSpan)
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem scan_sound {body : KBytes} {wires : List Buffer} {plans : List Plan}
    {index previousEnd : Nat} (success : scan body index previousEnd wires = .ok plans) :
    BuffersFit body.len previousEnd wires ∧ plans.map Plan.wire = wires ∧
      ∀ plan ∈ plans, plan.lengthPrefix.Wire body plan.wire := by
  induction wires generalizing index previousEnd plans with
  | nil => cases success; simp [BuffersFit]
  | cons wire tail ih =>
    rw [scan] at success
    split at success
    · rename_i fits
      obtain ⟨mode, modeOk, success⟩ := bind_ok success
      obtain ⟨rest, restOk, success⟩ := bind_ok success
      cases success
      obtain ⟨ordered, descriptors, encodings⟩ := ih restOk
      refine ⟨⟨fits, ordered⟩, by simp [descriptors], ?_⟩
      intro plan member
      rcases List.mem_cons.mp member with rfl | member
      · exact Silmaril.Formats.Arrow.BodyCompression.Internal.readLengthPrefix_sound (mapError_ok modeOk)
      · exact encodings plan member
    · contradiction

private theorem bufferBytes_sound {limit index : Nat} {plans : List Plan}
    (success : checkBufferBytes limit index plans = .ok ()) :
    ∀ plan ∈ plans, plan.compressedLength + plan.expandedLength ≤ limit := by
  induction plans generalizing index with
  | nil => simp
  | cons head tail ih =>
    rw [checkBufferBytes] at success
    dsimp only at success
    split at success
    · contradiction
    · rename_i within
      intro plan member
      rcases List.mem_cons.mp member with rfl | member
      · exact Nat.le_of_not_gt within
      · exact ih success _ member

private theorem expandBuffer_sound {limits : Limits} {body : KBytes}
    {plan : Plan} {buffer : Expanded} (source : body.wf = true)
    (extent : plan.wire.offset + plan.wire.length ≤ body.len)
    (encoding : plan.lengthPrefix.Wire body plan.wire)
    (success : expandBuffer limits body plan = .ok buffer) :
    buffer.plan = plan ∧ BufferWire limits body buffer := by
  obtain ⟨wire, mode⟩ := plan
  cases mode with
  | empty =>
    cases success
    exact ⟨rfl, encoding, rfl, rfl, rfl⟩
  | literal =>
    cases success
    have enough : 8 ≤ wire.length := encoding.1
    have bound : wire.offset + 8 + (wire.length - 8) ≤ body.len := by
      change wire.offset + wire.length ≤ body.len at extent
      omega
    exact ⟨rfl, encoding, KBytes.wf_slice _ _ _ source bound, KBytes.len_slice _ _ _,
      KBytes.toList_slice _ _ _ source bound⟩
  | compressed size =>
    have enough : 8 ≤ wire.length := encoding.1
    have bound : wire.offset + 8 + (wire.length - 8) ≤ body.len := by
      change wire.offset + wire.length ≤ body.len at extent
      omega
    simp only [expandBuffer] at success
    obtain ⟨bytes, decodeOk, success⟩ := bind_ok success
    cases success
    obtain ⟨wf, exactBytes⟩ := Silmaril.Formats.Arrow.BodyCompression.Internal.pack_sound bytes
    have frame := Silmaril.Formats.Compression.Lz4Frame.decode_sound decodeOk
    rw [payload, payloadSpan, KBytes.toList_slice _ _ _ source bound] at frame
    refine ⟨rfl, encoding, wf, ?_, ?_⟩
    · rw [← KBytes.length_toList _ wf, exactBytes]
      exact frame.outputLength
    · simpa only [exactBytes] using frame

private theorem expand_sound {limits : Limits} {body : KBytes}
    {plans : List Plan} {buffers : List Expanded} {index : Nat}
    (source : body.wf = true)
    (valid : ∀ plan ∈ plans, plan.wire.offset + plan.wire.length ≤ body.len ∧
      plan.lengthPrefix.Wire body plan.wire)
    (success : Internal.expand limits body index plans = .ok buffers) :
    buffers.map Expanded.plan = plans ∧ ∀ buffer ∈ buffers, BufferWire limits body buffer := by
  induction plans generalizing index buffers with
  | nil => cases success; simp
  | cons plan rest ih =>
    rw [Internal.expand] at success
    obtain ⟨head, headOk, success⟩ := bind_ok success
    obtain ⟨tail, tailOk, success⟩ := bind_ok success
    cases success
    obtain ⟨extent, encoding⟩ := valid plan (by simp)
    obtain ⟨planEq, headWire⟩ := expandBuffer_sound source extent encoding (mapError_ok headOk)
    obtain ⟨plansEq, tailWire⟩ := ih (fun p h => valid p (List.mem_cons_of_mem _ h)) tailOk
    refine ⟨by simp [planEq, plansEq], ?_⟩
    intro buffer member
    rcases List.mem_cons.mp member with rfl | member
    · exact headWire
    · exact tailWire buffer member

private theorem bodyExtent_sound {declared actual : Nat}
    (success : Silmaril.Formats.Arrow.BodyCompression.Internal.checkBodyExtent declared actual = .ok ()) :
    declared = actual ∧ actual % 8 = 0 := by
  unfold Silmaril.Formats.Arrow.BodyCompression.Internal.checkBodyExtent at success
  split at success
  · contradiction
  split at success
  · contradiction
  · rename_i exact
    simpa using exact

theorem prepare_sound {limits : Limits} {declared : Nat} {body : KBytes} {wires : List Buffer}
    {plans : List Plan} (prepared : Internal.prepare limits declared body wires = .ok plans) :
    PreparedWire limits declared body wires plans := by
  unfold Internal.prepare at prepared
  split at prepared
  · contradiction
  rename_i bodyBound
  split at prepared
  · contradiction
  rename_i count
  have countBound : wires.length ≤ limits.buffers := by
    rw [List.length_take] at count
    omega
  obtain ⟨_, extentOk, prepared⟩ := bind_ok prepared
  obtain ⟨extent, aligned⟩ := bodyExtent_sound (mapError_ok extentOk)
  split at prepared
  · contradiction
  split at prepared
  · contradiction
  rename_i sourceOk
  have source : body.wf = true := by simpa using sourceOk
  obtain ⟨scannedPlans, scanned, prepared⟩ := bind_ok prepared
  obtain ⟨_, bytesOk, prepared⟩ := bind_ok prepared
  have within := bufferBytes_sound bytesOk
  obtain ⟨layout, descriptors, encodings⟩ := scan_sound scanned
  dsimp at prepared
  split at prepared
  · contradiction
  rename_i compressed
  split at prepared
  · contradiction
  rename_i expanded
  have same := Except.ok.inj prepared
  subst plans
  exact ⟨source, extent, aligned, Nat.le_of_not_gt bodyBound, countBound, layout, descriptors,
    Nat.le_of_not_gt compressed, Nat.le_of_not_gt expanded,
    fun plan member => ⟨encodings plan member, within plan member⟩⟩

theorem readBody_sound {limits : Limits} {declared : Nat} {body : KBytes} {wires : List Buffer}
    {buffers : List Expanded} (success : Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.readBody limits declared body wires = .ok buffers) :
    BodyWire limits declared body wires buffers := by
  unfold Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.readBody at success
  obtain ⟨plans, prepared, decoded⟩ := bind_ok success
  obtain ⟨source, extent, aligned, bodyBound, countBound, layout, descriptors, compressed, expanded, exactPlans⟩ :=
    prepare_sound prepared
  have valid : ∀ plan ∈ plans, plan.wire.offset + plan.wire.length ≤ body.len ∧
      plan.lengthPrefix.Wire body plan.wire := by
    intro plan member
    have inWires : plan.wire ∈ wires := descriptors ▸ List.mem_map_of_mem member
    exact ⟨(BuffersFit.mem_fits layout inWires).2.2, (exactPlans plan member).1⟩
  obtain ⟨planEq, exact⟩ := expand_sound source valid decoded
  have lengthEq : buffers.map (·.bytes.len) = plans.map Plan.expandedLength := by
    rw [← planEq, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro buffer member
    exact (exact buffer member).2.2.1
  refine ⟨source, extent, aligned, bodyBound, countBound, layout, ?_, ?_, ?_, ?_⟩
  · rw [← descriptors, ← planEq, List.map_map]
    rfl
  · simpa only [← planEq, List.map_map, Function.comp_def] using compressed
  · exact lengthEq ▸ expanded
  · intro buffer member
    have wire := exact buffer member
    have inPlans : buffer.plan ∈ plans := planEq ▸ List.mem_map_of_mem member
    exact ⟨wire, wire.2.2.1 ▸ (exactPlans buffer.plan inPlans).2⟩

theorem buffer_at {limits : Limits} {declared : Nat} {body : KBytes} {wires : List Buffer}
    {buffers : List Expanded} (checked : BodyWire limits declared body wires buffers)
    {index : Nat} {wire : Buffer} (selected : wires[index]? = some wire) :
    ∃ buffer, buffers[index]? = some buffer ∧ buffer.plan.wire = wire ∧
      BufferWire limits body buffer ∧
      let physical := body.slice wire.offset wire.length
      physical.len = wire.length ∧ physical.toList = (body.toList.drop wire.offset).take wire.length := by
  have fits := BuffersFit.mem_fits checked.layout (List.mem_of_getElem? selected)
  rw [← checked.descriptors, List.getElem?_map] at selected
  cases found : buffers[index]? with
  | none => simp [found] at selected
  | some buffer =>
    simp only [found, Option.map_some, Option.some.injEq] at selected
    exact ⟨buffer, rfl, selected, (checked.exact buffer (List.mem_of_getElem? found)).1,
      KBytes.len_slice _ _ _, KBytes.toList_slice _ _ _ checked.source fits.2.2⟩

end Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame
