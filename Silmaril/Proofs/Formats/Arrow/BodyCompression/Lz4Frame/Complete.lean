module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Defs
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Formats.Compression.Lz4Frame.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

/-! Completeness of the BUFFER/LZ4_FRAME body reader for `BodyWire`, under
one representation assumption that the relation does not mention. -/

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Complete

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.BodyCompression
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame

theorem bindOk {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem readLengthPrefix_complete {body : KBytes} {wire : Buffer} {mode : LengthPrefix}
    (wired : mode.Wire body wire) :
    BodyCompression.Internal.readLengthPrefix body wire = .ok mode := by
  unfold BodyCompression.Internal.readLengthPrefix
  cases mode with
  | empty => simp only [LengthPrefix.Wire] at wired; simp [wired]
  | literal =>
    obtain ⟨long, word⟩ := wired
    rw [ite_eq_right (by omega), ite_eq_right (by omega), word]
    simp
  | compressed declared =>
    obtain ⟨long, small, word⟩ := wired
    rw [ite_eq_right (by omega), ite_eq_right (by omega), word]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem scan_complete {body : KBytes} :
    ∀ {index previousEnd : Nat} {plans : List Plan},
      BuffersFit body.len previousEnd (plans.map Plan.wire) →
      (∀ plan ∈ plans, plan.lengthPrefix.Wire body plan.wire) →
      Lz4Frame.Internal.scan body index previousEnd (plans.map Plan.wire) = .ok plans
  | _, _, [], _, _ => rfl
  | index, previousEnd, plan :: plans, fits, wired => by
    obtain ⟨headFits, restFits⟩ := fits
    simp only [List.map_cons, Lz4Frame.Internal.scan, ite_eq_left headFits, bindOk]
    refine ⟨plan.lengthPrefix, ?_, plans, ?_, rfl⟩
    · rw [readLengthPrefix_complete (wired plan List.mem_cons_self)]; rfl
    · exact scan_complete restFits fun p m => wired p (List.mem_cons_of_mem _ m)

theorem checkBufferBytes_complete {limit : Nat} :
    ∀ {index : Nat} {plans : List Plan},
      (∀ plan ∈ plans, plan.compressedLength + plan.expandedLength ≤ limit) →
      Lz4Frame.Internal.checkBufferBytes limit index plans = .ok ()
  | _, [], _ => rfl
  | index, plan :: plans, bounded => by
    simp only [Lz4Frame.Internal.checkBufferBytes]
    rw [ite_eq_right (by have := bounded plan List.mem_cons_self; omega)]
    exact checkBufferBytes_complete fun p m => bounded p (List.mem_cons_of_mem _ m)

/-- Expanding one buffer of the relation succeeds with the same plan and
the same logical bytes, in a well-formed rope. -/
theorem expandBuffer_complete {limits : Lz4Frame.Limits} {body : KBytes} {buffer : Expanded}
    (source : body.wf = true)
    (inside : buffer.plan.wire.offset + buffer.plan.wire.length ≤ body.len)
    (wired : BufferWire limits body buffer) :
    ∃ expanded, Lz4Frame.Internal.expandBuffer limits body buffer.plan = .ok expanded ∧
      expanded.plan = buffer.plan ∧ expanded.bytes.wf = true ∧
      expanded.bytes.toList = buffer.bytes.toList := by
  obtain ⟨⟨wire, mode⟩, bytes⟩ := buffer
  obtain ⟨prefixWire, _, _, content⟩ := wired
  simp only at inside prefixWire content ⊢
  have payloadList : 8 ≤ wire.length → (payload body wire).toList =
      (body.toList.drop (wire.offset + 8)).take (wire.length - 8) := fun long => by
    simp only [payload, payloadSpan]
    exact KBytes.toList_slice _ _ _ source (by omega)
  cases mode with
  | empty =>
    exact ⟨_, rfl, rfl, rfl, content.symm⟩
  | literal =>
    have := prefixWire.1
    refine ⟨_, rfl, rfl, KBytes.wf_slice _ _ _ source (by simp [payloadSpan]; omega), ?_⟩
    rw [payloadList this, content]
  | compressed size =>
    simp only at content
    have decoded := Silmaril.Formats.Compression.Lz4Frame.decode_eq_ok_iff.mpr content
    have packed := Internal.pack_sound bytes.toList
    refine ⟨⟨⟨wire, .compressed size⟩, BodyCompression.Internal.pack bytes.toList⟩, ?_, rfl,
      packed.1, packed.2⟩
    simp only [Lz4Frame.Internal.expandBuffer, payloadList prefixWire.1, decoded, bind, Except.bind,
      pure, Except.pure]

theorem expand_complete {limits : Lz4Frame.Limits} {body : KBytes} (source : body.wf = true) :
    ∀ {index : Nat} {buffers : List Expanded},
      (∀ buffer ∈ buffers, BufferWire limits body buffer ∧
        buffer.plan.wire.offset + buffer.plan.wire.length ≤ body.len) →
      ∃ out, Lz4Frame.Internal.expand limits body index (buffers.map (·.plan)) = .ok out ∧
        out.map (·.plan) = buffers.map (·.plan) ∧
        out.map (·.bytes.toList) = buffers.map (·.bytes.toList) ∧
        ∀ buffer ∈ out, buffer.bytes.wf = true
  | _, [], _ => ⟨[], rfl, rfl, rfl, by simp⟩
  | index, buffer :: buffers, wired => by
    obtain ⟨head, hHead, plan, wf, bytes⟩ := expandBuffer_complete source
      (wired buffer List.mem_cons_self).2 (wired buffer List.mem_cons_self).1
    obtain ⟨tail, hTail, plans, contents, wfs⟩ :=
      expand_complete source (index := index + 1) fun b m => wired b (List.mem_cons_of_mem _ m)
    refine ⟨head :: tail, ?_, by simp [plan, plans], by simp [bytes, contents], ?_⟩
    · simp only [List.map_cons, Lz4Frame.Internal.expand, hHead, hTail, Except.mapError, bind,
        Except.bind, pure, Except.pure]
    · intro b m
      rcases List.mem_cons.mp m with rfl | rest
      · exact wf
      · exact wfs b rest

theorem expandedLength_sum {limits : Lz4Frame.Limits} {body : KBytes} :
    ∀ {buffers : List Expanded}, (∀ buffer ∈ buffers, BufferWire limits body buffer) →
      ((buffers.map (·.plan)).map Plan.expandedLength).sum = (buffers.map (·.bytes.len)).sum
  | [], _ => rfl
  | buffer :: buffers, wired => by
    simp only [List.map_cons, List.sum_cons]
    rw [(wired buffer List.mem_cons_self).2.2.1,
      expandedLength_sum fun b m => wired b (List.mem_cons_of_mem _ m)]

/-- The preflight accepts every body of the relation whose rope is compact. -/
theorem prepare_complete {limits : Lz4Frame.Limits} {declared : Nat} {body : KBytes}
    {wires : List Buffer} {buffers : List Expanded}
    (wire : BodyWire limits declared body wires buffers)
    (compact : BodyCompression.Internal.compactSource 32 body = true) :
    Lz4Frame.Internal.prepare limits declared body wires = .ok (buffers.map (·.plan)) := by
  have plansWires : (buffers.map (·.plan)).map Plan.wire = wires := by
    rw [List.map_map]; exact wire.descriptors
  unfold Lz4Frame.Internal.prepare
  rw [ite_eq_right (by have := wire.bodyBound; omega)]
  rw [ite_eq_right (by
    have := wire.countBound
    simp only [List.length_take]; omega)]
  have extent : BodyCompression.Internal.checkBodyExtent declared body.len = .ok () := by
    unfold BodyCompression.Internal.checkBodyExtent
    rw [ite_eq_right (by have := wire.extent; omega),
      ite_eq_right (by have := wire.extent; have := wire.aligned; omega)]
  simp only [extent, Except.mapError, bind, Except.bind, compact, not_true_eq_false, ite_false,
    wire.source]
  have scanned := scan_complete (index := 0) (body := body) (plans := buffers.map (·.plan))
    (by rw [plansWires]; exact wire.layout)
    (by
      intro plan member
      obtain ⟨buffer, inBuffers, rfl⟩ := List.mem_map.mp member
      exact (wire.exact buffer inBuffers).1.1)
  rw [plansWires] at scanned
  rw [scanned]
  have bytesChecked := checkBufferBytes_complete (limit := limits.bufferBytes) (index := 0)
    (plans := buffers.map (·.plan)) (by
      intro plan member
      obtain ⟨buffer, inBuffers, rfl⟩ := List.mem_map.mp member
      have := (wire.exact buffer inBuffers)
      rw [← this.1.2.2.1]; exact this.2)
  simp only [bytesChecked]
  have compressed : ¬ limits.compressedBytes <
      ((buffers.map (·.plan)).map Plan.compressedLength).sum := by
    simp only [List.map_map, Function.comp_def]
    have := wire.compressedBound; omega
  have expanded : ¬ limits.expandedBytes <
      ((buffers.map (·.plan)).map Plan.expandedLength).sum := by
    rw [expandedLength_sum fun b m => (wire.exact b m).1]
    have := wire.expandedBound; omega
  rw [ite_eq_right compressed, ite_eq_right expanded]
  rfl

/-- The body reader succeeds on every body of the relation whose rope is
compact, and returns buffers with the same plans and logical bytes. -/
theorem readBody_complete {limits : Lz4Frame.Limits} {declared : Nat} {body : KBytes}
    {wires : List Buffer} {buffers : List Expanded}
    (wire : BodyWire limits declared body wires buffers)
    (compact : BodyCompression.Internal.compactSource 32 body = true) :
    ∃ out, Lz4Frame.readBody limits declared body wires = .ok out ∧
      out.map (·.plan) = buffers.map (·.plan) ∧
      out.map (·.bytes.toList) = buffers.map (·.bytes.toList) ∧
      ∀ buffer ∈ out, buffer.bytes.wf = true := by
  obtain ⟨out, hOut, plans, contents, wfs⟩ := expand_complete wire.source (index := 0)
    (buffers := buffers) fun buffer member =>
      ⟨(wire.exact buffer member).1, by
        have fits := BuffersFit.mem_fits wire.layout
          (show buffer.plan.wire ∈ wires by
            rw [← wire.descriptors]; exact List.mem_map_of_mem member)
        exact fits.2.2⟩
  refine ⟨out, ?_, plans, contents, wfs⟩
  simp only [Lz4Frame.readBody, prepare_complete wire compact, bind, Except.bind, hOut]

end Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Complete
