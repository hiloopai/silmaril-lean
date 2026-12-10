module

public import Silmaril.Numeric.Superaccumulator.Rounding.Defs
import Silmaril.Numeric.Ieee754.Std.CoreBridge

/-! Integer comparison and quotient rounding refine the rational IEEE grids. -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Rounding

open Silmaril.Numeric
open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std
open Silmaril.Numeric.Superaccumulator.Rounding
open Float.Model.UnpackedFloat (accuracyOfFraction)

theorem value_nonneg (x : Magnitude) : 0 ≤ x.value := by
  unfold Magnitude.value
  positivity

theorem value_zero (x : Magnitude) : x.value = 0 ↔ x.coeff = 0 := by
  simp [Magnitude.value, show (2 : ℚ) ^ x.exp ≠ 0 by positivity]

private theorem leading_log {x : Magnitude} (hx : x.coeff ≠ 0) :
    x.leading = Int.log 2 x.value := by
  have hp : 0 < x.value := lt_of_le_of_ne' (value_nonneg x) (mt (value_zero x).mp hx)
  rw [← Grid.floorLog2_eq hp, Magnitude.value, CoreBridge.floorLog2_dyadic (Nat.pos_of_ne_zero hx)]
  rfl

private theorem aligned (x : Magnitude) (q : ℤ) :
    (x.numAt q : ℚ) * 2 ^ min x.exp q = x.value := by
  have h : ((x.exp - q).toNat : ℤ) + min x.exp q = x.exp := by omega
  simp only [Magnitude.numAt, Magnitude.value, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), h]

theorem less_eq (x y : Magnitude) : x.less y = decide (x.value < y.value) := by
  unfold Magnitude.less
  by_cases hy : y.coeff = 0
  · simp [hy, (value_zero y).mpr hy, not_lt.mpr (value_nonneg x)]
  have yp : 0 < y.value := lt_of_le_of_ne' (value_nonneg y) (mt (value_zero y).mp hy)
  by_cases hx : x.coeff = 0
  · simp [hy, hx, (value_zero x).mpr hx, yp]
  have xp : 0 < x.value := lt_of_le_of_ne' (value_nonneg x) (mt (value_zero x).mp hx)
  simp only [hy, hx, ↓reduceIte]
  by_cases he : x.leading = y.leading
  · rw [ite_eq_left he, ← aligned x y.exp, ← aligned y x.exp, min_comm y.exp]
    simp only [mul_lt_mul_iff_of_pos_right (by positivity : (0 : ℚ) < 2 ^ min x.exp y.exp),
      Nat.cast_lt]
  · rw [ite_eq_right he, leading_log hx, leading_log hy]
    rw [leading_log hx, leading_log hy] at he
    by_cases h : x.value < y.value
    · simp [h, lt_of_le_of_ne (Int.log_mono_right xp h.le) he]
    · simp [h, not_lt.mpr (Int.log_mono_right (b := 2) yp (le_of_not_gt h))]

private theorem ratio (x : Magnitude) (q : ℤ) :
    (x.numAt q : ℚ) / x.denAt q = x.value / 2 ^ q := by
  have h : ((x.exp - q).toNat : ℤ) - ((q - x.exp).toNat : ℤ) = x.exp - q := by omega
  simp only [Magnitude.numAt, Magnitude.denAt, Magnitude.value, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_div_assoc, ← zpow_natCast, ← zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), h]

private theorem residual (x : Magnitude) (q : ℤ) :
    Conformance.AccuracySound (x.numAt q / x.denAt q)
      (accuracyOfFraction (x.numAt q % x.denAt q) (x.denAt q)) (x.value / 2 ^ q) := by
  rw [← ratio]
  exact Conformance.quotient_accuracySound _ _ (by unfold Magnitude.denAt; positivity)

theorem floor_eq (x : Magnitude) (q : ℤ) :
    ⌊x.value / 2 ^ q⌋₊ = x.numAt q / x.denAt q := by
  exact (Nat.floor_eq_iff (residual x q).nonneg).mpr (residual x q).bounds

theorem target_eq (g : Grid) (x : Magnitude) (hx : x.coeff ≠ 0) :
    target g x = g.qexpQ x.value := by
  simp only [target, Grid.qexpQ, Magnitude.leading, Magnitude.value,
    CoreBridge.floorLog2_dyadic (Nat.pos_of_ne_zero hx)]

theorem roundAt_eq (g : Grid) (mode : RoundingMode) (neg : Bool) (x : Magnitude)
    (hx : x.coeff ≠ 0) :
    (roundAt mode neg x (target g x)).1.value = g.roundMagQ mode neg x.value := by
  let q := target g x
  have hr := residual x q
  have hc := Conformance.roundMantissa_correct mode (signOf neg) _ _ _ hr
  have hp := CoreBridge.mantissaRounds_eq_pick hr.nonneg hc
  have hs : CoreBridge.negOf (signOf neg) = neg := by cases neg <;> rfl
  rw [hs] at hp
  unfold Grid.roundMagQ
  rw [← target_eq g x hx]
  dsimp only
  rw [CoreBridge.pick_scale _ _ _ (by positivity), ← hp]
  rfl

theorem lost_eq (mode : RoundingMode) (neg : Bool) (x : Magnitude) (q : ℤ) :
    (roundAt mode neg x q).2 = decide ((roundAt mode neg x q).1.value ≠ x.value) := by
  have h := residual x q
  have hb := Conformance.roundMantissa_bracket mode (signOf neg) (x.numAt q / x.denAt q)
    (accuracyOfFraction (x.numAt q % x.denAt q) (x.denAt q))
  have hz : (2 : ℚ) ^ q ≠ 0 := by positivity
  unfold roundAt
  dsimp only
  by_cases he : x.numAt q % x.denAt q = 0
  · simp [he, accuracyOfFraction, Conformance.AccuracySound] at h
    simp [he, accuracyOfFraction, Magnitude.value, ← h, hz]
  · simp only [accuracyOfFraction, he, ↓reduceIte, Conformance.AccuracySound] at h
    have hn : (roundAt mode neg x q).1.value ≠ x.value := by
      intro eq
      have hm : ((roundAt mode neg x q).1.coeff : ℚ) = x.value / 2 ^ q :=
        (eq_div_iff hz).mpr eq
      simp only [roundAt] at hm
      rcases hb with hb | hb <;> rw [hb] at hm
      · exact h.1.ne hm
      · exact h.2.1.ne' (by simpa using hm)
    change decide (_ ≠ 0) = decide ((roundAt mode neg x q).1.value ≠ x.value)
    simp [he, hn]

theorem normalization_exact (F : Interchange) (mode : RoundingMode) (neg : Bool)
    (x : Magnitude) (hx : x.coeff ≠ 0) :
    let r := (roundAt mode neg x (target F.fmt.grid x)).1
    let q := target F.fmt.grid r
    r.numAt q % r.denAt q = 0 := by
  intro r q
  by_cases hz : r.coeff = 0
  · simp [Magnitude.numAt, hz]
  have hp : 0 < r.value := lt_of_le_of_ne' (value_nonneg r) (mt (value_zero r).mp hz)
  have hrep : F.fmt.grid.Rep r.value := by
    rw [show r.value = _ from roundAt_eq _ _ _ _ hx]
    exact (F.fmt.grid.roundMagQ_spec F.fmt.one_le_prec mode neg (value_nonneg x)).rep
  have h := Interchange.rep_eq_floor_mul hrep hp
  rw [← Grid.qexpQ_eq _ hp, ← target_eq _ _ hz, floor_eq] at h
  have hm : (r.numAt q : ℚ) / r.denAt q = (↑(r.numAt q / r.denAt q) : ℚ) := by
    rw [ratio]
    exact (div_eq_iff (by positivity)).mpr h
  have hd : (r.denAt q : ℚ) ≠ 0 := by unfold Magnitude.denAt; positivity
  have he : r.numAt q = r.numAt q / r.denAt q * r.denAt q := by
    exact_mod_cast (div_eq_iff hd).mp hm
  rw [he, Nat.mul_mod_left]

end Silmaril.Proofs.Numeric.Superaccumulator.Rounding
