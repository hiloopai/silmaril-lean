module

public import Silmaril.Numeric.Approx.Formats.ExactViews.Defs
import Silmaril.Numeric.Approx.Formats.Thms
import Silmaril.Numeric.Ieee754.Decimal.Thms
import Silmaril.Numeric.Ieee754.DoubleDouble.Checked.Thms

public section

namespace Silmaril.Proofs.Numeric.Approx.Formats.ExactViews

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Formats
open Silmaril.Numeric.Ieee754

theorem ofRaw?_eq_some_iff (x : DoubleDouble) (y : FiniteDoubleDouble) :
    FiniteDoubleDouble.ofRaw? x = some y ↔ x = y.raw := by
  constructor
  · unfold FiniteDoubleDouble.ofRaw?
    split
    · intro h; exact congrArg FiniteDoubleDouble.raw (Option.some.inj h)
    · simp
  · rintro rfl
    simp [FiniteDoubleDouble.ofRaw?, y.valid]

theorem ofRaw?_eq_none_iff (x : DoubleDouble) :
    FiniteDoubleDouble.ofRaw? x = none ↔
      DoubleDouble.value? x.hi = none ∨ DoubleDouble.value? x.lo = none := by
  have hn : FiniteDoubleDouble.ofRaw? x = none ↔ x.toRat? = none := by
    unfold FiniteDoubleDouble.ofRaw?
    split <;> simp_all
    intro h; simp_all
  rw [hn, DoubleDouble.toRat?]
  cases DoubleDouble.value? x.hi <;> cases DoubleDouble.value? x.lo <;> simp

theorem dyadic_rat (x : FiniteDoubleDouble) {d : Dyadic} (h : x.raw.toDyadic? = some d) :
    d.toRat = x.toRat := by
  have he := x.raw.dyadic_value
  rw [h, Option.map_some] at he
  exact Option.some.inj (he.trans (Option.some_get x.valid).symm)

theorem doubleDouble_error :
    ErrorContract (fun q => (DoubleDouble.Checked.ofRat q).value.bind FiniteDoubleDouble.ofRaw?)
      (fun q => |q| ≤ Std.Interchange.binary64.fmt.maxFinite) id
      (fun q => max ((2 : ℚ) ^ (-106 : ℤ) * |q|) ((2 : ℚ) ^ (-1075 : ℤ))) := by
  intro q h
  obtain ⟨x, hx⟩ := DoubleDouble.Checked.ofRat_in_range h
  obtain ⟨-, r, hr, -, he⟩ := DoubleDouble.Checked.ofRat_spec hx
  let y : FiniteDoubleDouble := ⟨x, by simp [hr]⟩
  have hy : y.toRat = r := Option.get_of_eq_some y.valid hr
  refine ⟨y, r, ?_, ?_, he⟩
  · simp only [hx, Option.bind_some]
    exact (ofRaw?_eq_some_iff x y).mpr rfl
  · change Value.finite (y.toRat : ℝ) = _
    rw [hy]

theorem decimal_error (F : DecimalFormat) (mode : RoundingMode) :
    ErrorContract (fun q => some (Decimal.ofRatWith (F := F) mode q).value)
      (fun q => |q| ≤ F.maxFinite.value) id (decimalBudget F mode) := by
  intro q h
  obtain ⟨r, hd, -, he⟩ := (Decimal.ofRatWith_spec (F := F) mode q).error h
  refine ⟨_, Std.signed (decide (q < 0)) r, rfl, by rw [decimal_value, hd, datum_fin], ?_⟩
  have hq : Std.signed (decide (q < 0)) |q| = q := by
    rcases lt_or_ge q 0 with hn | hp
    · simp [Std.signed, hn, abs_of_neg hn]
    · simp [Std.signed, not_lt.mpr hp, abs_of_nonneg hp]
  unfold Decimal.ErrorBound at he
  rw [hq] at he
  cases mode <;> first | exact he | exact he.2.le

end Silmaril.Proofs.Numeric.Approx.Formats.ExactViews
