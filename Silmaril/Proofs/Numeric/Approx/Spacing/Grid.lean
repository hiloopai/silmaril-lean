module

public import Silmaril.Numeric.Approx.Spacing.Defs
import Silmaril.Numeric.FixedPoint.Thms
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Numeric.Approx.Spacing

open Silmaril.Numeric Silmaril.Numeric.Approx.Spacing

variable {S : ℚ → Prop}

theorem dense (x y : ℚ) : ¬ Adjacent (fun _ => True) x y := by
  rintro ⟨_, _, h, sep⟩
  rcases sep ((x + y) / 2) trivial with a | b <;> linarith

theorem reflect_adj (sym : ∀ x, S x → S (-x)) {x y : ℚ} (h : Adjacent S x y) :
    Adjacent S (-y) (-x) := by
  refine ⟨sym _ h.2.1, sym _ h.1, neg_lt_neg h.2.2.1, ?_⟩
  intro z hz
  rcases h.2.2.2 (-z) (sym _ hz) with a | b
  · right; linarith
  · left; linarith

theorem reflect_correct (sym : ∀ x, S x → S (-x)) {s : Sample} (h : s.Correct S) :
    s.reflect.Correct S := by
  obtain ⟨x, t, l, u⟩ := s
  obtain ⟨hx, ht, hl, hu⟩ := h
  refine ⟨sym _ hx, ht, ?_, ?_⟩
  · cases u with
    | some _ => exact reflect_adj sym hu
    | none =>
      change ∀ z, S z → -x ≤ z
      intro z hz
      have : -z ≤ x := hu _ (sym _ hz)
      linarith
  · cases l with
    | some _ => exact reflect_adj sym hl
    | none =>
      change ∀ z, S z → z ≤ -x
      intro z hz
      have : x ≤ -z := hl _ (sym _ hz)
      linarith

theorem indexed_correct {lo hi i : ℤ} {v : ℤ → ℚ} (size : lo < hi)
    (mono : StrictMonoOn v (Set.Icc lo hi)) (hi' : i ∈ Set.Icc lo hi) :
    (indexed lo hi v i).Correct (· ∈ v '' Set.Icc lo hi) := by
  have adj (j k : ℤ) (hj : j ∈ Set.Icc lo hi) (hk : k ∈ Set.Icc lo hi)
      (h : k = j + 1) : Adjacent (· ∈ v '' Set.Icc lo hi) (v j) (v k) := by
    refine ⟨⟨j, hj, rfl⟩, ⟨k, hk, rfl⟩, mono hj hk (by omega), ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    by_cases a : m ≤ j
    · exact .inl (mono.monotoneOn hm hj a)
    · exact .inr (mono.monotoneOn hk hm (by omega))
  have ⟨hl, hu⟩ := hi'
  have prev (h : lo < i) := adj (i - 1) i ⟨by omega, by omega⟩ hi' (by omega)
  have next (h : i < hi) := adj i (i + 1) hi' ⟨by omega, by omega⟩ rfl
  simp only [indexed, Sample.Correct]
  refine ⟨⟨i, hi', rfl⟩, ?_, ?_, ?_⟩
  · split
    · rename_i h
      exact sub_pos.mpr (next h.1).2.2.1
    · rename_i h
      have : lo < i := by
        by_contra a
        exact h ⟨by omega, .inr (by omega)⟩
      exact sub_pos.mpr (prev this).2.2.1
  · by_cases a : lo < i
    · simpa only [ite_eq_left a] using prev a
    · simp only [ite_eq_right a]
      rintro _ ⟨j, hj, rfl⟩
      exact mono.monotoneOn hi' hj (by have := hj.1; omega)
  · by_cases a : i < hi
    · simpa only [ite_eq_left a] using next a
    · simp only [ite_eq_right a]
      rintro _ ⟨j, hj, rfl⟩
      exact mono.monotoneOn hj hi' (by have := hj.2; omega)

theorem fixed_lawful (F : FixedPoint.Format) :
    Lawful (fun x : FixedPoint.Number F => some x.toRat) := by
  let v (i : ℤ) : ℚ := i * F.step
  have image : Image (fun x : FixedPoint.Number F => some x.toRat) =
      (· ∈ v '' Set.Icc F.storage.minValue F.storage.maxValue) := by
    funext q
    apply propext
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.raw, x.word.toInt_bounds, Option.some.inj hx⟩
    · rintro ⟨i, ⟨hl, hu⟩, rfl⟩
      cases h : FixedPoint.Number.ofRaw? F i with
      | none => have := (FixedPoint.Number.ofRaw?_eq_none_iff F i).mp h; omega
      | some x =>
        exact ⟨x, congrArg (some ∘ v) ((FixedPoint.Number.ofRaw?_eq_some_iff i x).mp h).symm⟩
  intro x
  refine ⟨rfl, ?_⟩
  intro s hs
  rw [image, ← Option.some.inj hs]
  apply indexed_correct _ _ x.word.toInt_bounds
  · have h : (1 : ℤ) < 2 ^ F.storage.width := one_lt_pow₀ (by decide) F.storage.positive.ne'
    have k : (0 : ℤ) < 2 ^ (F.storage.width - 1) := pow_pos (by decide) _
    unfold IntFormat.minValue IntFormat.maxValue
    cases F.storage.signedness <;> dsimp <;> omega
  · exact fun _ _ _ _ h => mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) F.step_pos

theorem fixed_ulp {F : FixedPoint.Format} (x : FixedPoint.Number F) :
    ulpAt x = some F.step := by
  change some (indexed _ _ _ x.raw).step = _
  simp [indexed, add_mul, sub_mul]

variable {α : Type*} [Silmaril.Numeric.Approx.GeneralView α]
  [Silmaril.Numeric.Approx.GeneralExactView α ℚ] [FiniteGrid α] [LawfulGrid α]

theorem gapUp_spec {a : α} {d : ℚ} (h : gapUp a = some d) :
    ∃ x, read? a = some x ∧ Adjacent (Image (read? (α := α))) x (x + d) := by
  obtain ⟨hv, hc⟩ := LawfulGrid.lawful a
  cases hs : sample? a with
  | none => simp [gapUp, hs] at h
  | some s =>
    refine ⟨s.value, by simpa [hs] using hv.symm, ?_⟩
    have hu := (hc s hs).2.2.2
    cases hy : s.upper with
    | none => simp [gapUp, hs, hy] at h
    | some y =>
      simp [gapUp, hs, hy] at h
      rw [hy] at hu
      rwa [show s.value + d = y by linarith]

theorem gapDown_spec {a : α} {d : ℚ} (h : gapDown a = some d) :
    ∃ x, read? a = some x ∧ Adjacent (Image (read? (α := α))) (x - d) x := by
  obtain ⟨hv, hc⟩ := LawfulGrid.lawful a
  cases hs : sample? a with
  | none => simp [gapDown, hs] at h
  | some s =>
    refine ⟨s.value, by simpa [hs] using hv.symm, ?_⟩
    have hl := (hc s hs).2.2.1
    cases hy : s.lower with
    | none => simp [gapDown, hs, hy] at h
    | some y =>
      simp [gapDown, hs, hy] at h
      rw [hy] at hl
      rwa [show s.value - d = y by linarith]

theorem epsilon_eq (a : α) :
    epsilon? a = if read? a = some 1 then gapUp a else none := by
  rw [← (LawfulGrid.lawful a).1]
  cases hs : sample? a with
  | none => simp [epsilon?, hs]
  | some s =>
    by_cases h : s.value = 1 <;> simp [epsilon?, gapUp, hs, h]

end Silmaril.Proofs.Numeric.Approx.Spacing
