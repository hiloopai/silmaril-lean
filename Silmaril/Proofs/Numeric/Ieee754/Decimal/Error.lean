module

public import Silmaril.Numeric.Ieee754.Decimal.Defs
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Conversion
import Silmaril.Numeric.Ieee754.DecimalLattice
import Mathlib.Tactic.Linarith

/-! # Absolute and directed error on the decimal grid -/

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Decimal

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Decimal

variable {F : DecimalFormat}

private theorem pick_error (mode : RoundingMode) (neg : Bool) (even : Prop) [Decidable even]
    (x d u : ℚ) (hd : d < x) (hu : x < u) (gap : u - d = power (qexp F x)) :
    ErrorBound F mode neg x (Std.pick mode neg even x d u) := by
  cases mode <;> cases neg <;>
    simp only [ErrorBound, Std.pick, Std.pickBy, Std.signed, Bool.false_eq_true, ↓reduceIte,
      abs_le, abs_lt] <;>
    (try split_ifs) <;> repeat' constructor
  all_goals linarith

theorem error {mode : RoundingMode} {neg : Bool} {x : ℚ} {out : Result (Decimal F)}
    (spec : RoundSpec F mode neg x out) (hx : x ≤ F.maxFinite.value) :
    ∃ r, out.value.datum = .fin neg r ∧ 0 ≤ r ∧ ErrorBound F mode neg x r := by
  obtain ⟨d, u, hb, hr⟩ := spec
  obtain ⟨hd, hu, dl, uu, low, high, parity⟩ := hb
  have pos : 0 ≤ d.value := mul_nonneg (Nat.cast_nonneg _) (power_positive _).le
  have top := high F.maxFinite F.maxFinite_fits.1 hx
  let r := Std.pick mode neg (d.coefficient % 2 = 0) x d.value u.value
  have ends : r = d.value ∨ r = u.value := Std.pickBy_cases _ _ _ _ _ _ _
  have bounds : 0 ≤ r ∧ r ≤ F.maxFinite.value := by
    rcases ends with h | h <;> rw [h]
    · exact ⟨pos, dl.trans hx⟩
    · exact ⟨(pos.trans dl).trans uu, top⟩
  dsimp only at hr
  rw [ite_eq_right (not_lt.mpr bounds.2)] at hr
  refine ⟨r, hr.1, bounds.1, ?_⟩
  by_cases he : d.value = u.value
  · have rx : r = x := by
      rw [show r = d.value by simp [r, ← he, Std.pick_self]]
      exact le_antisymm dl (he.symm ▸ uu)
    rw [rx]
    have hp := power_positive (qexp F x)
    cases mode <;> simp [ErrorBound, hp] <;> exact div_nonneg hp.le (by decide)
  · have strictD : d.value < x := lt_of_le_of_ne dl fun h =>
      he (le_antisymm (dl.trans uu) (high d hd h.ge))
    have strictU : x < u.value := lt_of_le_of_ne uu fun h =>
      he (le_antisymm (dl.trans uu) (low u hu h.ge))
    exact pick_error mode neg _ x _ _ strictD strictU
      (bracket_gap F (pos.trans dl) ⟨hd, hu, dl, uu, low, high, parity⟩ he)

end Silmaril.Proofs.Numeric.Ieee754.Decimal
