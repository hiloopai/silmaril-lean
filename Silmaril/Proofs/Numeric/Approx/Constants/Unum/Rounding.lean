module

public import Silmaril.Numeric.Approx.Constants.Unum.Defs
import Silmaril.Numeric.Approx.Constants.Thms
import Silmaril.Numeric.Unum.TypeIII.Thms

/-! # Positive real threshold cells agree with standard rational rounding -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Constants.Unum

open Silmaril.Numeric.Approx.Constants Silmaril.Numeric.Unum.TypeIII
open Posit

variable {i : Interval} {n k : ℕ} {x : ℝ}

theorem interior (hx : i.Contains x) (hc : i.PositOK n k) : PositInterior n k x := by
  obtain ⟨h0, _, hl, hu, left, right⟩ := hc
  exact ⟨lt_of_le_of_lt (Rat.cast_nonneg.mpr h0) hx.1, hl, hu,
    fun h => lt_of_le_of_lt (Rat.cast_le.mpr (left h)) hx.1,
    fun h => hx.2.trans_le (Rat.cast_le.mpr (right h))⟩

theorem round_interior (h : 2 ≤ n) {q : ℚ} (hc : PositInterior n k (q : ℝ)) :
    roundRat h q = word h false k := by
  have pos : 0 < q := Rat.cast_pos.mp hc.pos
  have sign : decide (q < 0) = false := by simp [not_lt.mpr pos.le]
  by_cases low : q < valueAt n false k
  · rcases hc.first.eq_or_lt with rfl | hk
    · simpa only [sign] using roundRat_first h pos.ne' (by rw [sign]; exact low.le)
    · have l : 1 ≤ k - 1 := by omega
      have u : k - 1 < lastPayload n := by have := hc.last; omega
      have t := Rat.cast_lt.mp (hc.lower hk)
      have v := (threshold_between h false l u).1.trans t
      have e : k - 1 + 1 = k := by omega
      rw [roundRat_between h l u v.le (by rwa [e])]
      simp [select, t.ne', not_lt.mpr t.le, e]
  · have high := le_of_not_gt low
    rcases hc.last.lt_or_eq with hk | rfl
    · have t := Rat.cast_lt.mp (hc.upper hk)
      have v := t.trans (threshold_between h false hc.first hk).2
      rw [roundRat_between h hc.first hk high v]
      simp [select, t]
    · simpa only [sign] using roundRat_last h pos.ne' (by rw [sign]; exact high)

theorem word_bits (h : 2 ≤ n) (p : Posit n) : word h false p.bits.toNat = p := by
  cases p
  simp [word]

-- Two open cells containing the same real would also share a rational.
private theorem left_neighborhood (hc : PositInterior n k x) :
    ∃ l : ℝ, l < x ∧ ∀ y, l < y → y ≤ x → PositInterior n k y := by
  by_cases hk : 1 < k
  · refine ⟨max 0 (threshold n false (k - 1) : ℝ), max_lt hc.pos (hc.lower hk), ?_⟩
    intro y h hy
    exact ⟨(max_lt_iff.mp h).1, hc.first, hc.last, fun _ => (max_lt_iff.mp h).2,
      fun t => lt_of_le_of_lt hy (hc.upper t)⟩
  · exact ⟨0, hc.pos, fun _ h hy => ⟨h, hc.first, hc.last, fun t => (hk t).elim,
      fun t => lt_of_le_of_lt hy (hc.upper t)⟩⟩

theorem unique {p b : Posit n} (hp : PositInterior n p.bits.toNat x)
    (hb : PositInterior n b.bits.toNat x) : p = b := by
  obtain ⟨l, hl, pl⟩ := left_neighborhood hp
  obtain ⟨m, hm, bm⟩ := left_neighborhood hb
  obtain ⟨q, hq, hx⟩ := exists_rat_btwn (max_lt hl hm)
  have hp' := round_interior p.valid (pl q (max_lt_iff.mp hq).1 hx.le)
  have hb' := round_interior p.valid (bm q (max_lt_iff.mp hq).2 hx.le)
  simpa only [word_bits] using hp'.symm.trans hb'

theorem posit_iff (h : 2 ≤ n) (p : Posit n) :
    i.posit? h = some p ↔ i.PositOK n p.bits.toNat := by
  constructor
  · simp only [Interval.posit?]
    split
    · intro he
      cases Option.some.inj he
      assumption
    · simp
  · intro hc
    have mid : i.Contains (i.midpoint : ℝ) := by
      have ho := (Rat.cast_lt (K := ℝ)).mpr hc.2.1
      unfold Interval.Contains Interval.midpoint
      push_cast
      constructor <;> linarith
    have hp := (round_interior h (interior mid hc)).trans (word_bits h p)
    simp only [Interval.posit?, hp, hc, ↓reduceIte]

theorem posit_spec (hx : i.Contains x) {h : 2 ≤ n} {p : Posit n}
    (hp : i.posit? h = some p) : PositCorrect i x p := by
  have hc := interior hx ((posit_iff h p).mp hp)
  refine ⟨hc, ?_, Interval.error_lt hx _⟩
  simpa only [word_bits] using toRat?_word h false hc.first hc.last

end Silmaril.Proofs.Numeric.Approx.Constants.Unum
