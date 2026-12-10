module

public import Silmaril.Numeric.Unum.TypeIII.Defs
import Silmaril.Proofs.Numeric.Unum.TypeIII.Branch
import Silmaril.Proofs.Numeric.Unum.TypeIII.Posit
import Silmaril.Proofs.Numeric.Unum.TypeIII.Value

/-! Bisection on each sign branch implements the decision rule in §4.1. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeIII

open Silmaril.Numeric.Unum.TypeIII Posit
open Silmaril.Numeric.Ieee754.Bisection

variable {n i : Nat} {s : Bool} {x : ℚ}

theorem bracket (h : 2 ≤ n) (hl : valueAt n s 1 ≤ x) (hr : x < valueAt n s (lastPayload n)) :
    let j := lastLE (valueAt n s) x 1 (lastPayload n)
    1 ≤ j ∧ j < lastPayload n ∧ valueAt n s j ≤ x ∧ x < valueAt n s (j + 1) := by
  have hp := last_pos h
  have he : 1 ≠ lastPayload n := by intro he; rw [← he] at hr; exact hr.not_ge hl
  exact lastLE_spec _ _ _ _ (by omega) hl hr

private theorem lastLE_between (h : 2 ≤ n) (hi : 1 ≤ i) (hj : i < lastPayload n)
    (hl : valueAt n s i ≤ x) (hr : x < valueAt n s (i + 1)) :
    lastLE (valueAt n s) x 1 (lastPayload n) = i := by
  have left := (valueAt_le h s hi hj.le).trans hl
  have right := hr.trans_le (valueAt_le h s hj le_rfl)
  let j := lastLE (valueAt n s) x 1 (lastPayload n)
  obtain ⟨_, hj', h₁, h₂⟩ := bracket h left right
  change j = i
  rcases lt_trichotomy j i with lt | eq | gt
  · exact False.elim (h₂.not_ge ((valueAt_le h s lt hj.le).trans hl))
  · exact eq
  · exact False.elim (hr.not_ge ((valueAt_le h s gt hj'.le).trans h₁))

theorem roundIndex_between (h : 2 ≤ n) (hi : 1 ≤ i) (hj : i < lastPayload n)
    (hl : valueAt n s i ≤ x) (hr : x < valueAt n s (i + 1)) :
    roundIndex n s x = select n s x i := by
  have left := (valueAt_le h s hi hj.le).trans hl
  have right := hr.trans_le (valueAt_le h s hj le_rfl)
  simp only [roundIndex, left.not_gt, right.not_ge, ↓reduceIte, lastLE_between h hi hj hl hr]

theorem roundIndex_last (h : 2 ≤ n) (hx : valueAt n s (lastPayload n) ≤ x) :
    roundIndex n s x = lastPayload n := by
  have := (valueAt_le h s (last_pos h) le_rfl).trans hx
  simp [roundIndex, this.not_gt, hx]

theorem roundIndex_at (h : 2 ≤ n) (s : Bool) (hi : 1 ≤ i) (hj : i ≤ lastPayload n) :
    roundIndex n s (valueAt n s i) = i := by
  rcases hj.lt_or_eq with hj | rfl
  · rw [roundIndex_between h hi hj le_rfl (valueAt_lt h s (by omega) hj)]
    simp [select, (threshold_between h s hi hj).1]
  · exact roundIndex_last h le_rfl

theorem roundIndex_first (h : 2 ≤ n) (hx : x ≤ valueAt n s 1) : roundIndex n s x = 1 := by
  rcases hx.lt_or_eq with hl | rfl
  · simp [roundIndex, hl]
  · exact roundIndex_at h s le_rfl (last_pos h)

theorem roundIndex_bounds (h : 2 ≤ n) (s : Bool) (x : ℚ) :
    1 ≤ roundIndex n s x ∧ roundIndex n s x ≤ lastPayload n := by
  have hp := last_pos h
  by_cases hl : x ≤ valueAt n s 1
  · rw [roundIndex_first h hl]; omega
  by_cases hr : valueAt n s (lastPayload n) ≤ x
  · rw [roundIndex_last h hr]; omega
  obtain ⟨hi, hj, h₁, h₂⟩ := bracket h (le_of_not_ge hl) (lt_of_not_ge hr)
  rw [roundIndex_between h hi hj h₁ h₂]
  simp only [select]
  split <;> omega

private theorem branch_sign (hl : valueAt n s i ≤ x) {j : Nat} (hr : x ≤ valueAt n s j) :
    x ≠ 0 ∧ decide (x < 0) = s := by
  cases s
  · have h := (value_pos _).trans_le hl
    exact ⟨h.ne', by simp [h.not_gt]⟩
  · have h := hr.trans_lt (value_neg _)
    exact ⟨h.ne, by simp [h]⟩

theorem roundRat_between (h : 2 ≤ n) (hi : 1 ≤ i) (hj : i < lastPayload n)
    (hl : valueAt n s i ≤ x) (hr : x < valueAt n s (i + 1)) :
    roundRat h x = word h s (select n s x i) := by
  obtain ⟨hz, hs⟩ := branch_sign hl hr.le
  simp only [roundRat, hz, hs, ↓reduceIte, roundIndex_between h hi hj hl hr]

theorem roundRat_at (h : 2 ≤ n) (s : Bool) (hi : 1 ≤ i) (hj : i ≤ lastPayload n) :
    roundRat h (valueAt n s i) = word h s i := by
  obtain ⟨hz, hs⟩ := branch_sign (le_refl (valueAt n s i)) le_rfl
  simp only [roundRat, hz, hs, ↓reduceIte, roundIndex_at h s hi hj]

theorem roundRat_toRat? (h : 2 ≤ n) {p : Posit n} (hp : p.toRat? = some x) :
    roundRat h x = p := by
  by_cases hz : p.payload = 0
  · simp only [toRat?, decode, hz, ↓reduceIte] at hp
    split at hp
    · cases hp
    · rename_i hs
      have he : p = zero h := by
        rw [← word_of_payload p, hz]
        simp [word, hs, zero]
      simp [he, ← Option.some.inj hp, roundRat]
  · have hi : 1 ≤ p.payload := by omega
    have hj : p.payload ≤ lastPayload n := by have := payload_lt p; unfold lastPayload; omega
    rw [← word_of_payload p, toRat?_word _ _ hi hj, Option.some.injEq] at hp
    rw [← hp, roundRat_at h _ hi hj, word_of_payload]

theorem ofRat?_eq_some_iff (h : 2 ≤ n) (x : ℚ) (p : Posit n) :
    ofRat? h x = some p ↔ p.toRat? = some x := by
  constructor
  · simp only [ofRat?]
    split
    · intro eq; cases eq; assumption
    · simp
  · intro hp
    simp [ofRat?, roundRat_toRat? h hp, hp]

theorem roundRat_threshold (h : 2 ≤ n) (s : Bool) (hi : 1 ≤ i) (hj : i < lastPayload n) :
    roundRat h (threshold n s i) = word h s (if i % 2 = 0 then i else i + 1) := by
  obtain ⟨hl, hr⟩ := threshold_between h s hi hj
  rw [roundRat_between h hi hj hl.le hr]
  simp [select]

theorem roundRat_error (h : 2 ≤ n) (x : ℚ) :
    ∃ y, (roundRat h x).toRat? = some y ∧ |y - x| ≤ errorBound n x := by
  by_cases hz : x = 0
  · subst x
    exact ⟨0, by simp [roundRat, toRat?_zero], by simp [errorBound]⟩
  let s := decide (x < 0)
  obtain ⟨ha, hb⟩ := roundIndex_bounds h s x
  refine ⟨valueAt n s (roundIndex n s x), ?_, ?_⟩
  · simp only [roundRat, hz, ↓reduceIte]
    exact toRat?_word h s ha hb
  simp only [errorBound, hz, ↓reduceIte]
  by_cases hl : x < valueAt n s 1
  · rw [ite_eq_left hl, roundIndex_first h hl.le, abs_of_nonneg (sub_nonneg.mpr hl.le)]
  rw [ite_eq_right hl]
  by_cases hr : valueAt n s (lastPayload n) ≤ x
  · rw [ite_eq_left hr, roundIndex_last h hr, abs_of_nonpos (sub_nonpos.mpr hr), neg_sub]
  rw [ite_eq_right hr]
  obtain ⟨hi, hj, he, hf⟩ := bracket h (le_of_not_gt hl) (lt_of_not_ge hr)
  let j := lastLE (valueAt n s) x 1 (lastPayload n)
  change _ ≤ if x = valueAt n s j then 0 else
    max (threshold n s j - valueAt n s j) (valueAt n s (j + 1) - threshold n s j)
  by_cases heq : x = valueAt n s j
  · rw [ite_eq_left heq, heq, roundIndex_at h s hi hj.le, sub_self, abs_zero]
  rw [ite_eq_right heq, roundIndex_between h hi hj he hf]
  simp only [select]
  split
  · rename_i hleft
    have hx : x ≤ threshold n s j := hleft.elim LT.lt.le (fun h => h.1.le)
    rw [abs_of_nonpos (sub_nonpos.mpr he), neg_sub]
    exact (sub_le_sub_right hx _).trans (le_max_left _ _)
  · rename_i hright
    have hx : threshold n s j ≤ x := le_of_not_gt (fun h => hright (.inl h))
    rw [abs_of_nonneg (sub_nonneg.mpr hf.le)]
    exact (sub_le_sub_left hx _).trans (le_max_right _ _)

theorem roundRat_nonzero (h : 2 ≤ n) (hx : x ≠ 0) :
    ∃ y, (roundRat h x).toRat? = some y ∧ y ≠ 0 ∧ (y < 0 ↔ x < 0) := by
  let s := decide (x < 0)
  obtain ⟨hi, hj⟩ := roundIndex_bounds h s x
  let y := valueAt n s (roundIndex n s x)
  obtain ⟨hz, hs⟩ := branch_sign (le_refl y) le_rfl
  refine ⟨y, ?_, hz, ?_⟩
  · simp only [roundRat, hx, ↓reduceIte]
    exact toRat?_word h s hi hj
  · simpa only [s, decide_eq_decide] using hs

theorem errorBound_between (h : 2 ≤ n) (hi : 1 ≤ i) (hj : i < lastPayload n)
    (hl : valueAt n s i < x) (hr : x < valueAt n s (i + 1)) :
    errorBound n x = max (threshold n s i - valueAt n s i) (valueAt n s (i + 1) - threshold n s i) := by
  obtain ⟨hz, hs⟩ := branch_sign hl.le hr.le
  have left := (valueAt_le h s hi hj.le).trans hl.le
  have right := hr.trans_le (valueAt_le h s hj le_rfl)
  simp only [errorBound, hz, hs, left.not_gt, right.not_ge, lastLE_between h hi hj hl.le hr,
    hl.ne', ↓reduceIte]

theorem errorBound_eq_zero (h : 2 ≤ n) (x : ℚ) :
    errorBound n x = 0 ↔ ∃ p : Posit n, p.toRat? = some x := by
  constructor
  · intro he
    obtain ⟨y, hy, herr⟩ := roundRat_error h x
    rw [he, abs_nonpos_iff, sub_eq_zero] at herr
    exact ⟨_, herr ▸ hy⟩
  rintro ⟨p, hp⟩
  have hround : (roundRat h x).toRat? = some x := by rw [roundRat_toRat? h hp, hp]
  by_cases hz : x = 0
  · simp [hz, errorBound]
  let s := decide (x < 0)
  obtain ⟨hi, hj⟩ := roundIndex_bounds h s x
  simp only [roundRat, hz, ↓reduceIte] at hround
  rw [toRat?_word h s hi hj, Option.some.injEq] at hround
  simp only [errorBound, hz, ↓reduceIte]
  by_cases hl : x < valueAt n s 1
  · rw [roundIndex_first h hl.le] at hround
    exact (hl.ne' hround).elim
  rw [ite_eq_right hl]
  by_cases hr : valueAt n s (lastPayload n) ≤ x
  · rw [roundIndex_last h hr] at hround
    rw [ite_eq_left hr, hround, sub_self]
  obtain ⟨ha, hb, he, hf⟩ := bracket h (le_of_not_gt hl) (lt_of_not_ge hr)
  rw [roundIndex_between h ha hb he hf] at hround
  simp only [select] at hround
  split at hround
  · rw [ite_eq_right hr, ite_eq_left hround.symm]
  · exact (hf.ne' hround).elim

theorem ofRat?_between (h : 2 ≤ n) (hi : 1 ≤ i) (hj : i < lastPayload n)
    (hl : valueAt n s i < x) (hr : x < valueAt n s (i + 1)) : ofRat? h x = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro p hp
  have he := (errorBound_eq_zero h x).2 ⟨p, (ofRat?_eq_some_iff h x p).1 hp⟩
  rw [errorBound_between h hi hj hl hr] at he
  have ht := (threshold_between h s hi hj).1
  exact (ne_of_gt ((sub_pos.mpr ht).trans_le (le_max_left _ _))) he

theorem roundRat_underflow (h : 2 ≤ n) (hx : x ≠ 0) (hl : |x| ≤ valueAt n false 1) :
    (roundRat h x).toRat? = some (if x < 0 then -valueAt n false 1 else valueAt n false 1) := by
  simp only [roundRat, hx, ↓reduceIte]
  by_cases hs : x < 0
  · have he : valueAt n true (lastPayload n) = -valueAt n false 1 := by
      rw [valueAt_first h, valueAt_last h]; rfl
    have hr : valueAt n true (lastPayload n) ≤ x := by
      rw [he, neg_le]; exact (neg_le_abs x).trans hl
    simp only [hs, decide_true, ↓reduceIte, roundIndex_last h hr,
      toRat?_word h true (last_pos h) le_rfl, he]
  · have hr : x ≤ valueAt n false 1 := (le_abs_self x).trans hl
    simp only [hs, decide_false, ↓reduceIte, roundIndex_first h hr,
      toRat?_word h false le_rfl (last_pos h)]

theorem roundRat_overflow (h : 2 ≤ n) (hr : valueAt n false (lastPayload n) ≤ |x|) :
    let v := valueAt n false (lastPayload n)
    (roundRat h x).toRat? = some (if x < 0 then -v else v) := by
  have hp : 0 < valueAt n false (lastPayload n) := value_pos _
  have hx : x ≠ 0 := abs_pos.mp (hp.trans_le hr)
  simp only [roundRat, hx, ↓reduceIte]
  by_cases hs : x < 0
  · have he : valueAt n true 1 = -valueAt n false (lastPayload n) := by
      rw [valueAt_first h, valueAt_last h]; rfl
    have hl : x ≤ valueAt n true 1 := by
      rw [he, le_neg]; rwa [abs_of_neg hs] at hr
    simp only [hs, decide_true, ↓reduceIte, roundIndex_first h hl,
      toRat?_word h true le_rfl (last_pos h), he]
  · rw [abs_of_nonneg (le_of_not_gt hs)] at hr
    simp only [hs, decide_false, ↓reduceIte, roundIndex_last h hr,
      toRat?_word h false (last_pos h) le_rfl]

end Silmaril.Proofs.Numeric.Unum.TypeIII
