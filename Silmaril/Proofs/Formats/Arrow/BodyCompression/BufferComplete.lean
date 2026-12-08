module

public import Silmaril.Formats.Arrow.BodyCompression.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Readback
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

/-! Completeness of the BUFFER/ZSTD buffer stage: descriptor planning, the
aggregate expansion check and per-buffer expansion accept every buffer of the
relation, with the same plans and logical bytes. The frame-reader input and
window guards follow from the witness. The buffer-byte and compressed-byte
budgets are characterized declaratively. The frame-work budgets are not
treated here. -/

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.BufferComplete

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.BodyCompression
open Silmaril.Formats.Arrow.BodyCompression.Internal
open Silmaril.Formats.Compression.Zstd.CheckedFrame

theorem readLengthPrefix_complete {body : KBytes} {wire : Buffer} {mode : LengthPrefix}
    (wired : mode.Wire body wire) : readLengthPrefix body wire = .ok mode := by
  unfold readLengthPrefix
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

theorem planBuffer_complete {body : KBytes} {plan : BufferPlan}
    (wired : EncodingWire body plan.wire plan.encoding) :
    planBuffer body plan.wire = .ok plan := by
  obtain ⟨wire, encoding⟩ := plan
  cases encoding with
  | empty =>
    simp [planBuffer, readLengthPrefix_complete (mode := .empty) wired, Except.map,
      LengthPrefix.zstdEncoding]
  | literal =>
    simp [planBuffer, readLengthPrefix_complete (mode := .literal) wired, Except.map,
      LengthPrefix.zstdEncoding]
  | zstd declared =>
    simp [planBuffer, readLengthPrefix_complete (mode := .compressed declared) wired,
      Except.map, LengthPrefix.zstdEncoding]

theorem planBuffers_complete {body : KBytes} :
    ∀ {index : Nat} {plans : List BufferPlan},
      (∀ plan ∈ plans, EncodingWire body plan.wire plan.encoding) →
      planBuffers body index (plans.map (·.wire)) = .ok plans
  | _, [], _ => rfl
  | index, plan :: plans, wired => by
    have head := planBuffer_complete (wired plan List.mem_cons_self)
    have tail := planBuffers_complete (index := index + 1)
      (fun p m => wired p (List.mem_cons_of_mem _ m))
    simp [planBuffers, head, tail, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- The aggregate expansion check accepts every plan list within its limit. -/
theorem checkExpansion_complete {limit : Nat} {plans : List BufferPlan}
    (bound : (plans.map BufferPlan.expandedLength).sum ≤ limit) :
    checkExpansion limit plans = .ok () := by
  simp [checkExpansion, Nat.not_lt.mpr bound]

private theorem forIn_yield {α ε : Type} {l : List α} {F : α → Nat → Except ε (ForInStep Nat)}
    {g : α → Nat} {cap : Nat}
    (step : ∀ x ∈ l, ∀ c, c + g x ≤ cap → F x c = .ok (.yield (c + g x))) :
    ∀ {c : Nat}, c + (l.map g).sum ≤ cap → forIn l c F = .ok (c + (l.map g).sum) := by
  induction l with
  | nil => intro c _; simp [pure, Except.pure]
  | cons x xs ih =>
    intro c bound
    simp only [List.map_cons, List.sum_cons] at bound ⊢
    rw [List.forIn_cons, step x List.mem_cons_self c (by omega)]
    have rest := ih (fun y m => step y (List.mem_cons_of_mem _ m)) (c := c + g x) (by omega)
    simp only [bind, Except.bind, rest]
    congr 1
    omega

/-- The per-buffer charge (wire payload of a compressed buffer plus its
expanded length) and the running compressed charge of `measureBufferBytes`,
stated declaratively. -/
@[expose] def wireCharge (plan : BufferPlan) : Nat :=
  match plan.encoding with
  | .zstd _ => (payloadSpan plan.wire).length
  | _ => 0

/-- The buffer-byte and compressed-byte preflight accepts every plan list
whose per-buffer charges fit `bufferBytes` and whose total compressed charge
fits `compressedBytes`. -/
theorem measureBufferBytes_complete {limits : BodyCompression.Limits} {plans : List BufferPlan}
    (perBuffer : ∀ plan ∈ plans, wireCharge plan + plan.expandedLength ≤ limits.bufferBytes)
    (aggregate : (plans.map wireCharge).sum ≤ limits.compressedBytes) :
    measureBufferBytes limits plans = .ok (plans.map wireCharge).sum := by
  unfold measureBufferBytes
  dsimp only
  have total : ((plans.zipIdx).map (fun x => wireCharge x.1)).sum =
      (plans.map wireCharge).sum := by
    rw [show (fun x : BufferPlan × Nat => wireCharge x.1) = wireCharge ∘ Prod.fst from rfl,
      ← List.map_map, List.zipIdx_map_fst]
  rw [forIn_yield (g := fun x : BufferPlan × Nat => wireCharge x.1)
    (cap := limits.compressedBytes) ?step (c := 0) (by rw [total]; omega), total]
  · simp [bind, Except.bind, pure, Except.pure]
  case step =>
    rintro ⟨plan, index⟩ member c bound
    have fits := perBuffer plan (List.fst_mem_of_mem_zipIdx member)
    obtain ⟨span, encoding⟩ := plan
    cases encoding <;>
    · simp only [wireCharge] at fits bound
      have notOver := Nat.not_lt.mpr fits
      have notTotal := Nat.not_lt.mpr bound
      simp only [notOver, notTotal, ↓reduceIte]
      rfl

/-- One buffer of the relation is expanded with the same plan and logical
bytes. The ZSTD frame reader's input and window guards follow from the
witness: the frame input is the payload, and `BufferWire` bounds the window. -/
theorem expandBuffer_complete {limits : BodyCompression.Limits} {body : KBytes}
    {buffer : ExpandedBuffer}
    (source : body.wf = true)
    (inside : buffer.plan.wire.offset + buffer.plan.wire.length ≤ body.len)
    (wire : BufferWire limits body buffer) :
    ∃ out, expandBuffer limits body buffer.plan = .ok out ∧ out.plan = buffer.plan ∧
      out.bytes.wf = true ∧ out.bytes.toList = buffer.bytes.toList := by
  obtain ⟨⟨span, encoding⟩, bytes⟩ := buffer
  obtain ⟨encoded, wf, len, exact⟩ := wire
  cases encoding with
  | empty =>
    exact ⟨⟨⟨span, .empty⟩, KBytes.empty⟩, rfl, rfl, rfl, exact.symm⟩
  | literal =>
    have long : 8 ≤ span.length := encoded.1
    have bound : span.offset + 8 + (span.length - 8) ≤ body.len := by
      change span.offset + span.length ≤ body.len at inside
      omega
    refine ⟨⟨⟨span, .literal⟩, payload body span⟩, rfl, rfl,
      KBytes.wf_slice _ _ _ source bound, ?_⟩
    rw [payload, payloadSpan, KBytes.toList_slice _ _ _ source bound]
    exact exact.symm
  | zstd declared =>
    obtain ⟨header, frame, window⟩ := exact
    have long : 8 ≤ span.length := encoded.1
    have bound : span.offset + 8 + (span.length - 8) ≤ body.len := by
      change span.offset + span.length ≤ body.len at inside
      omega
    have payloadList : (payload body span).toList =
        (body.toList.drop (span.offset + 8)).take (span.length - 8) := by
      rw [payload, payloadSpan, KBytes.toList_slice _ _ _ source bound]
    have payloadLen : (payload body span).len = span.length - 8 := by
      simp [payload, payloadSpan, KBytes.len_slice]
    have inputLength : ((body.toList.drop (span.offset + 8)).take (span.length - 8)).length =
        span.length - 8 := by
      rw [List.length_take, List.length_drop, KBytes.length_toList _ source]
      change span.offset + span.length ≤ body.len at inside
      omega
    have decoded := Huffman.decode_complete frame (by rw [inputLength]; exact Nat.le_refl _) window
    have sized : bytes.toList.length = declared := by
      rw [KBytes.length_toList _ wf]; exact len
    obtain ⟨packWf, packList⟩ := Proofs.Formats.Arrow.BodyCompression.pack_sound bytes.toList
    refine ⟨⟨⟨span, .zstd declared⟩, pack bytes.toList⟩, ?_, rfl, packWf, packList⟩
    simp only [expandBuffer, payloadLen, payloadList, decoded, Except.mapError, bind,
      Except.bind, sized, ite_true]

theorem expandBuffers_complete {limits : BodyCompression.Limits} {body : KBytes}
    (source : body.wf = true) :
    ∀ {index : Nat} {buffers : List ExpandedBuffer},
      (∀ buffer ∈ buffers, buffer.plan.wire.offset + buffer.plan.wire.length ≤ body.len ∧
        BufferWire limits body buffer) →
      ∃ out, expandBuffers limits body index (buffers.map (·.plan)) = .ok out ∧
        out.map (·.plan) = buffers.map (·.plan) ∧
        out.map (·.bytes.toList) = buffers.map (·.bytes.toList) ∧
        ∀ buffer ∈ out, buffer.bytes.wf = true
  | _, [], _ => ⟨[], rfl, rfl, rfl, by simp⟩
  | index, buffer :: buffers, valid => by
    obtain ⟨inside, wire⟩ := valid buffer List.mem_cons_self
    obtain ⟨head, headOk, headPlan, headWf, headList⟩ := expandBuffer_complete source inside wire
    obtain ⟨tail, tailOk, tailPlans, tailLists, tailWf⟩ := expandBuffers_complete source
      (index := index + 1) (fun b m => valid b (List.mem_cons_of_mem _ m))
    refine ⟨head :: tail, ?_, by simp [headPlan, tailPlans], by simp [headList, tailLists], ?_⟩
    · simp [expandBuffers, headOk, tailOk, Except.mapError, bind, Except.bind, pure,
        Except.pure]
    · intro b member
      rcases List.mem_cons.mp member with rfl | member
      · exact headWf
      · exact tailWf b member

/-- For buffers of the relation, the aggregate expansion budget of the
preflight is the one `BuffersWire` already states. -/
theorem checkExpansion_of_buffersWire {limits : BodyCompression.Limits} {body : KBytes}
    {wires : List Buffer}
    {buffers : List ExpandedBuffer} (wire : BuffersWire limits body wires buffers) :
    checkExpansion limits.expandedBytes (buffers.map (·.plan)) = .ok () := by
  apply checkExpansion_complete
  have same : (buffers.map (·.plan)).map BufferPlan.expandedLength =
      buffers.map (·.bytes.len) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro buffer member
    exact ((wire.exact buffer member).2.2.1).symm
  rw [same]
  exact wire.expandedBound

/-! ## `readBuffers` over `BuffersWire` -/

private theorem checkBodyExtent_complete {declared actual : Nat} (extent : declared = actual)
    (aligned : actual % 8 = 0) : checkBodyExtent declared actual = .ok () := by
  subst extent
  simp [checkBodyExtent, aligned]

private theorem checkSource_complete {source : Source} {bytes : KBytes}
    (compact : compactSource 32 bytes = true) : checkSource source bytes = .ok () := by
  simp [checkSource, compact]

private theorem checkBodySource_complete {body : KBytes} (wf : body.wf = true) :
    checkBodySource body = .ok () := by
  simp [checkBodySource, wf]

/-- Completeness of `readBuffers` over `BuffersWire`. The relation supplies the
body well-formedness, the descriptor layout, every buffer's length word and
logical bytes, and the aggregate expansion budget. The remaining admission
premises are reader caps or representation guards that it does not mention:

* the body-size cap and the descriptor-count cap;
* the declared body length and its 8-byte alignment;
* the `compactSource 32` rope guard;
* the per-buffer and compressed-byte budgets, stated declaratively;
* the frame-work preflight `measureFrameWork`, the only computational
  premise. Its block-count, history-work and entropy-work charges are
  computed by a scanner over the raw block headers and are not characterized
  declaratively. -/
theorem readBuffers_complete {limits : BodyCompression.Limits} {declared : Nat} {body : KBytes}
    {wires : List Buffer} {buffers : List ExpandedBuffer}
    (wire : BuffersWire limits body wires buffers)
    (bodyBound : body.len ≤ limits.observation.ipc.bodyBytes)
    (countBound : wires.length ≤ descriptorCap limits)
    (extent : declared = body.len) (aligned : body.len % 8 = 0)
    (compact : compactSource 32 body = true)
    (perBuffer : ∀ buffer ∈ buffers,
      wireCharge buffer.plan + buffer.bytes.len ≤ limits.bufferBytes)
    (compressed : (buffers.map (wireCharge ·.plan)).sum ≤ limits.compressedBytes)
    (frameWork : ∃ work, measureFrameWork limits body (buffers.map (·.plan)) = .ok work) :
    ∃ out, readBuffers limits declared body wires = .ok out ∧
      out.map (·.plan) = buffers.map (·.plan) ∧
      out.map (·.bytes.toList) = buffers.map (·.bytes.toList) ∧
      ∀ buffer ∈ out, buffer.bytes.wf = true := by
  obtain ⟨source, layout, descriptors, exact, expandedBound⟩ := wire
  obtain ⟨work, measured⟩ := frameWork
  have wiresEq : wires = (buffers.map (·.plan)).map (·.wire) := by
    rw [← descriptors, List.map_map]; rfl
  have inside : ∀ buffer ∈ buffers,
      buffer.plan.wire.offset + buffer.plan.wire.length ≤ body.len := by
    intro buffer member
    exact (BuffersFit.mem_fits layout
      (descriptors ▸ List.mem_map_of_mem (f := (·.plan.wire)) member)).2.2
  have planned := planBuffers_complete (body := body) (index := 0)
    (plans := buffers.map (·.plan)) (by
      intro plan member
      obtain ⟨buffer, member', rfl⟩ := List.mem_map.mp member
      exact (exact buffer member').1)
  have expansion := checkExpansion_of_buffersWire
    ⟨source, layout, descriptors, exact, expandedBound⟩
  have charged := measureBufferBytes_complete (limits := limits)
    (plans := buffers.map (·.plan)) (by
      intro plan member
      obtain ⟨buffer, member', rfl⟩ := List.mem_map.mp member
      rw [← (exact buffer member').2.2.1]
      exact perBuffer buffer member')
    (by rw [List.map_map]; exact compressed)
  obtain ⟨out, expanded, plans, lists, wf⟩ := expandBuffers_complete source (index := 0)
    (buffers := buffers) fun buffer member => ⟨inside buffer member, exact buffer member⟩
  refine ⟨out, ?_, plans, lists, wf⟩
  have countFits : ¬ (wires.take (descriptorCap limits + 1)).length > descriptorCap limits := by
    rw [List.length_take]; omega
  have notBig : ¬ body.len > limits.observation.ipc.bodyBytes := by omega
  rw [readBuffers]
  simp only [notBig, countFits, ite_false]
  rw [← wiresEq] at planned
  simp [checkBodyExtent_complete extent aligned, checkSource_complete compact,
    checkBodySource_complete source, layout, prepareBuffers, planned, expansion, measured,
    charged, expanded, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem plans_of_planBuffers {limits : BodyCompression.Limits} {body : KBytes}
    {wires : List Buffer} {buffers : List ExpandedBuffer}
    (wire : BuffersWire limits body wires buffers) {plans : List BufferPlan}
    (planned : planBuffers body 0 wires = .ok plans) : buffers.map (·.plan) = plans := by
  have complete := planBuffers_complete (body := body) (index := 0)
    (plans := buffers.map (·.plan)) (by
      intro plan member
      obtain ⟨buffer, member', rfl⟩ := List.mem_map.mp member
      exact (wire.exact buffer member').1)
  have wiresEq : (buffers.map (·.plan)).map (·.wire) = wires := by
    rw [List.map_map]; exact wire.descriptors
  rw [wiresEq, planned] at complete
  exact (Except.ok.inj complete).symm

end Silmaril.Proofs.Formats.Arrow.BodyCompression.BufferComplete
