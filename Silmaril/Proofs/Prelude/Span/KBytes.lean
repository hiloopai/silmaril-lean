module

public import Silmaril.Prelude.Span.KBytes.Defs
public import Silmaril.Prelude.Bytes.Equiv.Defs
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.Span.KBytes

open Silmaril Silmaril.KBytes

theorem slice_eq_some_iff {source result : KBytes} {span : Span.Absolute} :
    source.sliceSpan? span = some result ↔
      span.Fits source.len ∧ result = source.slice span.start span.length := by
  unfold sliceSpan?
  split <;> simp_all [eq_comm]

theorem slice_spec {source result : KBytes} {span : Span.Absolute} (wf : source.wf = true)
    (h : source.sliceSpan? span = some result) :
    result.wf = true ∧ result.len = span.length ∧
      result.toList = (source.toList.drop span.start).take span.length := by
  rcases slice_eq_some_iff.mp h with ⟨fits, rfl⟩
  exact ⟨wf_slice _ _ _ wf fits, len_slice _ _ _, toList_slice _ _ _ wf fits⟩

theorem length_erase (source : KBytes) (wf : source.wf = true) :
    source.eraseSpanLayout.length = source.len := by
  induction source with
  | leaf => rfl
  | node n left right leftIH rightIH =>
    rcases (show n = left.len + right.len ∧ left.wf = true ∧ right.wf = true by
      simpa [KBytes.wf, Bool.and_eq_true, beq_iff_eq, and_assoc] using wf) with ⟨sum, hl, hr⟩
    simp [eraseSpanLayout, SpanLayout.length, len, leftIH hl, rightIH hr, sum]

theorem reconstruct_eq_none_iff {source : KBytes} {layout : SpanLayout} {start : Nat} :
    layout.reconstruct source start = none ↔ ¬ (layout.spanAt start).Fits source.len := by
  unfold SpanLayout.reconstruct
  split <;> simp_all

private theorem go_layout (source : KBytes) (layout : SpanLayout) (start : Nat) :
    (SpanLayout.reconstruct.go source layout start).eraseSpanLayout = layout ∧
      (SpanLayout.reconstruct.go source layout start).len = layout.length ∧
      (SpanLayout.reconstruct.go source layout start).wf = true := by
  induction layout generalizing start with
  | leaf => exact ⟨rfl, rfl, rfl⟩
  | node left right leftIH rightIH =>
    obtain ⟨leftShape, leftLen, leftWf⟩ := leftIH start
    obtain ⟨rightShape, rightLen, rightWf⟩ := rightIH (start + left.length)
    refine ⟨?_, ?_, wf_append leftWf rightWf⟩
    · change SpanLayout.node _ _ = SpanLayout.node left right
      rw [leftShape, rightShape]
    · change (SpanLayout.reconstruct.go source left start).len +
        (SpanLayout.reconstruct.go source right (start + left.length)).len =
          left.length + right.length
      rw [leftLen, rightLen]

private theorem append_windows (items : List UInt8) (start left right : Nat) :
    (items.drop start).take left ++ (items.drop (start + left)).take right =
      (items.drop start).take (left + right) := by
  rw [← List.drop_drop, List.take_add]

private theorem go_bytes (source : KBytes) (wf : source.wf = true)
    (layout : SpanLayout) (start : Nat) (fits : (layout.spanAt start).Fits source.len) :
    (SpanLayout.reconstruct.go source layout start).toList =
      (source.toList.drop start).take layout.length := by
  induction layout generalizing start with
  | leaf n => exact unpack_read source wf fits
  | node left right leftIH rightIH =>
    simp only [SpanLayout.spanAt, Span.Absolute.Fits, Span.Absolute.stop, SpanLayout.length] at fits
    have leftFits : (left.spanAt start).Fits source.len := by
      change start + left.length ≤ source.len
      omega
    have rightFits : (right.spanAt (start + left.length)).Fits source.len := by
      change start + left.length + right.length ≤ source.len
      omega
    rw [SpanLayout.reconstruct.go, toList_append, leftIH start leftFits,
      rightIH (start + left.length) rightFits, append_windows]
    rfl

theorem reconstruct_layout {source result : KBytes} {layout : SpanLayout} {start : Nat}
    (h : layout.reconstruct source start = some result) :
    result.eraseSpanLayout = layout ∧ result.len = layout.length ∧ result.wf = true := by
  unfold SpanLayout.reconstruct at h
  split at h
  · exact (Option.some.inj h) ▸ go_layout source layout start
  · contradiction

theorem toList_reconstruct {source result : KBytes} {layout : SpanLayout} {start : Nat}
    (wf : source.wf = true) (h : layout.reconstruct source start = some result) :
    result.toList = (source.toList.drop start).take layout.length := by
  unfold SpanLayout.reconstruct at h
  split at h
  · rename_i fits
    exact (Option.some.inj h) ▸ go_bytes source wf layout start fits
  · contradiction

theorem reconstruct_erase (source : KBytes) (wf : source.wf = true) :
    ∃ result, source.eraseSpanLayout.reconstruct source 0 = some result ∧
      result.eraseSpanLayout = source.eraseSpanLayout ∧ result ≈ source := by
  have length := length_erase source wf
  have fits : (source.eraseSpanLayout.spanAt 0).Fits source.len := by
    simp [SpanLayout.spanAt, Span.Absolute.Fits, Span.Absolute.stop, length]
  have rebuilt : source.eraseSpanLayout.reconstruct source 0 =
      some (SpanLayout.reconstruct.go source source.eraseSpanLayout 0) := by
    simp [SpanLayout.reconstruct, fits]
  refine ⟨_, rebuilt, (reconstruct_layout rebuilt).1, ?_⟩
  show _ = _
  simpa [length, ← length_toList source wf] using toList_reconstruct wf rebuilt

end Silmaril.Proofs.Prelude.Span.KBytes
