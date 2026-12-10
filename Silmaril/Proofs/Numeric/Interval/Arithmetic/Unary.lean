module

public import Silmaril.Numeric.Interval.Arithmetic.Defs
public import Silmaril.Numeric.Interval.Thms

public section

namespace Silmaril.Proofs.Numeric.Interval.Arithmetic

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Interval
open Silmaril.Numeric.Approx

variable {F : Std.Interchange}

private theorem datum_zero : (0 : Binary F).datum = .fin false 0 := by
  have h := Binary.ofRatWith_spec (F := F) .nearestTiesToEven 0
  simp at h
  exact (h.unique (Std.roundSpec_zero _ _ _ _)).1

private theorem zero_lower {x : ℝ} (hx : 0 ≤ x) : OrderedLE (0 : Binary F).datum (x : EReal) := by
  rw [datum_zero]
  change (((0 : ℚ) : ℝ) : EReal) ≤ x
  simpa only [Rat.cast_zero, EReal.coe_le_coe_iff] using hx

theorem square_mem {i : Interval F} {x : ℝ} (hx : i.Contains x) : i.square.Contains (x * x) := by
  have h := normalize_mem.mpr hx
  unfold square
  cases e : i.normalize <;> rw [e] at h
  case invalid | empty => exact h.elim
  rename_i l u
  dsimp only
  cases hf : finiteBounds? l u
  · exact ⟨zero_lower (mul_self_nonneg x), by rw [datum_infinity]; exact le_top⟩
  rename_i ab
  obtain ⟨a, b⟩ := ab
  obtain ⟨ha, hb⟩ := (finiteBounds_mem hf).mp h
  apply ofRat_mem
  · split
    · simpa using mul_self_nonneg x
    rename_i hs
    push_cast
    rcases not_and_or.mp hs with hs | hs
    · exact (min_le_left _ _).trans (mul_self_le_mul_self (Rat.cast_nonneg.mpr (le_of_not_ge hs)) ha)
    · have hh : 0 ≤ -(b : ℝ) := neg_nonneg.mpr (Rat.cast_nonpos.mpr (le_of_not_ge hs))
      have := mul_self_le_mul_self hh (neg_le_neg hb)
      simpa using (min_le_right ((a : ℝ) * a) _).trans this
  · push_cast
    rcases le_total 0 x with hp | hn
    · exact (mul_self_le_mul_self hp hb).trans (le_max_right _ _)
    · have := mul_self_le_mul_self (neg_nonneg.mpr hn) (neg_le_neg ha)
      simpa using this.trans (le_max_left _ ((b : ℝ) * b))

private theorem root_spec (mode : RoundingMode) {l : Binary F} {s : Bool} {m : ℚ}
    (he : l.datum = .fin s m) (hn : 0 ≤ Std.signed s m) :
    let r := Binary.sqrtWith mode l
    ∃ t : Bool, ∃ y : ℝ, (if t then -y else y) = Real.sqrt (Std.signed s m) ∧
      Std.RoundSpec F.fmt .afterRounding mode t y r.value.datum r.flags := by
  have h := Binary.sqrtWith_spec mode l
  rw [he] at h
  by_cases hz : m = 0
  · subst m
    refine ⟨s, 0, by simp [Std.signed], ?_⟩
    simpa [Std.exactSqrt, Std.Deliver] using h
  have hm := F.encoding.decode_nonneg _ _ _ he
  cases s
  · refine ⟨false, Real.sqrt m, rfl, ?_⟩
    simpa [Std.exactSqrt, Std.Deliver, hz, abs_of_nonneg (Real.sqrt_nonneg _)] using h
  · exact (hz (le_antisymm (neg_nonneg.mp hn) hm)).elim

private theorem negative_iff (s : Bool) (m : ℚ) :
    (Std.Datum.fin s m).compareValue (.fin false 0) = some .lt ↔ Std.signed s m < 0 := by
  rw [← Formats.datum_orderedLT]
  change ((Std.signed s m : ℝ) : EReal) < (((0 : ℚ) : ℝ) : EReal) ↔ _
  rw [EReal.coe_lt_coe_iff, Rat.cast_lt]

private theorem lower_root {l : Binary F} {x : ℝ} (h : OrderedLE l.datum (x : EReal)) :
    OrderedLE (if l.datum.compareValue (.fin false 0) = some .lt then (0 : Binary F)
      else (Binary.sqrtWith .towardNegative l).value).datum (Real.sqrt x : EReal) := by
  split
  · exact zero_lower (Real.sqrt_nonneg x)
  rename_i hn
  cases he : l.datum <;> rw [he] at hn h
  case nan => exact h.elim
  case inf s =>
    cases s
    · exact ((EReal.coe_lt_top x).not_ge h).elim
    · exact (hn rfl).elim
  case fin s m =>
    have hs := le_of_not_gt (mt (negative_iff s m).mpr hn)
    obtain ⟨t, y, eq, spec⟩ := root_spec .towardNegative he hs
    rcases round_lower spec with e | ⟨r, e, hr⟩
    · rw [e]; exact bot_le
    rw [eq] at hr
    rw [e]
    exact EReal.coe_le_coe (hr.trans (Real.sqrt_le_sqrt (EReal.coe_le_coe_iff.mp h)))

private theorem upper_root {u : Binary F} {x : ℝ} (hx : 0 ≤ x) (h : OrderedLE (x : EReal) u.datum) :
    u.datum.compareValue (.fin false 0) ≠ some .lt ∧
      OrderedLE (Real.sqrt x : EReal) (Binary.sqrtWith .towardPositive u).value.datum := by
  cases he : u.datum <;> rw [he] at h
  case nan => exact h.elim
  case inf s =>
    cases s
    · have spec := Binary.sqrtWith_spec .towardPositive u
      rw [he] at spec
      exact ⟨by decide, by rw [spec.1]; exact le_top⟩
    · exact ((EReal.bot_lt_coe x).not_ge h).elim
  case fin s m =>
    have h' : x ≤ (Std.signed s m : ℝ) := EReal.coe_le_coe_iff.mp h
    have hs := Rat.cast_nonneg.mp (hx.trans h')
    refine ⟨mt (negative_iff s m).mp hs.not_gt, ?_⟩
    obtain ⟨t, y, eq, spec⟩ := root_spec .towardPositive he hs
    rcases round_upper spec with e | ⟨r, e, hr⟩
    · rw [e]; exact le_top
    rw [eq] at hr
    rw [e]
    exact EReal.coe_le_coe ((Real.sqrt_le_sqrt h').trans hr)

theorem sqrt_mem {i : Interval F} {x : ℝ} (hx : i.Contains x) (hn : 0 ≤ x) :
    i.sqrt.Contains (Real.sqrt x) := by
  have h := normalize_mem.mpr hx
  unfold sqrt
  cases e : i.normalize <;> rw [e] at h
  case invalid | empty => exact h.elim
  rename_i l u
  obtain ⟨hneg, hu⟩ := upper_root hn h.2
  simp only [hneg, ↓reduceIte]
  exact ⟨lower_root h.1, hu⟩

theorem square_mem_ext {i : Interval F} {x : EReal} (hx : i.ContainsExt x) :
    i.square.ContainsExt (x * x) := by
  by_cases hr : ∃ r : ℝ, x = r
  · obtain ⟨r, rfl⟩ := hr
    exact square_mem hx
  have h := normalize_mem.mpr hx
  unfold square
  cases e : i.normalize <;> rw [e] at h
  case invalid | empty => exact h.elim
  rename_i l u
  dsimp only
  cases hf : finiteBounds? l u
  · simp only [ContainsExt, datum_infinity, datum_zero]
    change (((0 : ℚ) : ℝ) : EReal) ≤ x * x ∧ x * x ≤ ⊤
    induction x <;> simp_all
  rename_i ab
  obtain ⟨a, b⟩ := ab
  obtain ⟨r, he, _⟩ := finiteBounds_ext hf h
  exact (hr ⟨r, he⟩).elim

theorem sqrt_top {i : Interval F} (hx : i.ContainsExt ⊤) : i.sqrt.ContainsExt ⊤ := by
  have h := normalize_mem.mpr hx
  unfold sqrt
  cases e : i.normalize <;> rw [e] at h
  case invalid | empty => exact h.elim
  rename_i l u
  obtain ⟨hl, hu⟩ := h
  have he : u.datum = .inf false := by
    cases hd : u.datum <;> rw [hd] at hu
    case nan => exact hu.elim
    case fin => exact ((EReal.coe_lt_top _).not_ge hu).elim
    case inf s =>
      cases s
      · rfl
      · exact (not_le_of_gt (bot_lt_top : (⊥ : EReal) < ⊤) hu).elim
  have spec := Binary.sqrtWith_spec .towardPositive u
  rw [he] at spec
  have hg : u.datum.compareValue (.fin false 0) ≠ some .lt := by rw [he]; decide
  simp only [hg, ↓reduceIte, ContainsExt, spec.1]
  refine ⟨?_, le_rfl⟩
  split
  · rw [datum_zero]; exact le_top
  rename_i hn
  cases hd : l.datum <;> rw [hd] at hl hn
  case nan => exact hl.elim
  case inf s =>
    cases s
    · have hs := Binary.sqrtWith_spec .towardNegative l
      rw [hd] at hs
      rw [hs.1]
      exact le_rfl
    · exact (hn rfl).elim
  case fin s m =>
    obtain ⟨_, _, _, hs⟩ := root_spec .towardNegative hd (le_of_not_gt (mt (negative_iff s m).mpr hn))
    rcases round_lower hs with e | ⟨_, e, _⟩ <;> rw [e] <;> exact le_top

end Silmaril.Proofs.Numeric.Interval.Arithmetic
