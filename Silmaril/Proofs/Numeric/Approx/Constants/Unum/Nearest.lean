module

public import Silmaril.Numeric.Approx.Constants.Unum.Defs
import Silmaril.Proofs.Numeric.Approx.Constants.Unum.Rounding
import Silmaril.Numeric.Unum.TypeIII.Thms

/-! # Absolute distance on the finite posit image -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Constants.Unum

open Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Constants Silmaril.Numeric.Unum.TypeIII
open Posit

variable {n k : ℕ} {q : ℚ} {b : Posit n}

private theorem positive_range (hb : b.toRat? = some q) (hq : 0 < q) :
    valueAt n false 1 ≤ q ∧ q ≤ valueAt n false (lastPayload n) := by
  obtain ⟨d, hd, he⟩ := Option.map_eq_some_iff.mp hb
  have hn : d ≠ 0 := by rintro rfl; simp at he; linarith
  simpa [valueAt_first b.valid, valueAt_last b.valid, he, abs_of_pos hq] using
    b.magnitude_bounds d hd hn

private theorem no_between (hb : b.toRat? = some q) (hl : 1 ≤ k) (hu : k < lastPayload n)
    (h1 : valueAt n false k < q) (h2 : q < valueAt n false (k + 1)) : False :=
  (ofRat?_eq_none_iff b.valid q).mp (ofRat?_between b.valid hl hu h1 h2) b hb

private theorem below (hb : b.toRat? = some q) (hl : 1 ≤ k) (hu : k ≤ lastPayload n)
    (hq : q < valueAt n false k) : q ≤ Interval.predecessor n k := by
  by_cases h : k = 1
  · subst k
    simp only [Interval.predecessor, ↓reduceIte]
    exact le_of_not_gt (fun hpos => hq.not_ge (positive_range hb hpos).1)
  · rw [Interval.predecessor, ite_eq_right h]
    by_contra! hh
    exact no_between hb (by omega) (by omega) hh (by rwa [Nat.sub_add_cancel hl])

private theorem above (hb : b.toRat? = some q) (hl : 1 ≤ k) (hu : k ≤ lastPayload n)
    (hq : valueAt n false k < q) :
    k < lastPayload n ∧ valueAt n false (k + 1) ≤ q := by
  have hpos : 0 < valueAt n false k := Fields.value_pos _
  have hlt : k < lastPayload n := lt_of_le_of_ne hu (fun he =>
    (he ▸ hq).not_ge (positive_range hb (hpos.trans hq)).2)
  exact ⟨hlt, le_of_not_gt (fun hh => no_between hb hl hlt hq hh)⟩

theorem posit_nearest {i : Interval} {x : ℝ} (hx : i.Contains x) (p : Posit n)
    (h : i.PositBest n p.bits.toNat) :
    NearestValue x p (valueAt n false p.bits.toNat) := by
  obtain ⟨_, hl, hu, lower, upper⟩ := h
  have hp := toRat?_word p.valid false hl hu
  rw [word_bits] at hp
  refine ⟨(p.toRat?_eq_some _).mp hp, ?_⟩
  rintro y ⟨b, hb⟩ hy
  rw [Posit.toValue_eq] at hb
  cases hd : b.decode with
  | none => rw [hd] at hb; contradiction
  | some d =>
    rw [hd] at hb
    have hv : (d.toRat : ℝ) = y := Value.finite_inj.mp hb
    have hbq : b.toRat? = some d.toRat := by simp [Posit.toRat?, hd]
    subst y
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hq := (Rat.cast_le (K := ℝ)).mpr (below hbq hl hu (Rat.cast_lt.mp hlt))
      have hm := (Rat.cast_le (K := ℝ)).mpr lower
      push_cast at hm
      rw [abs_lt]
      constructor <;> linarith [hx.1, neg_le_abs ((d.toRat : ℝ) - x)]
    · obtain ⟨hk, hq⟩ := above hbq hl hu (Rat.cast_lt.mp hgt)
      have hs := (Rat.cast_le (K := ℝ)).mpr hq
      have hm := (Rat.cast_le (K := ℝ)).mpr (upper hk)
      push_cast at hm
      rw [abs_lt]
      constructor <;> linarith [hx.2, le_abs_self ((d.toRat : ℝ) - x)]

end Silmaril.Proofs.Numeric.Approx.Constants.Unum
