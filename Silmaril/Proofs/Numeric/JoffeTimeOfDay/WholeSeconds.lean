module

public import Silmaril.Numeric.JoffeTimeOfDay.Defs
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.Arithmetic
import Init.Omega

public section

namespace Silmaril.Proofs.Numeric.JoffeTimeOfDay

open Silmaril.Numeric.JoffeTimeOfDay

theorem traditional1FP_eq {t : Nat} (ht : t ≤ 2257198) : traditional1FP t = elapsed t := by
  have hrest : t - t / 3600 * 3600 = t % 3600 := by omega
  have hr : t % 3600 ≤ 97612918 := by omega
  have hsec : t % 3600 - (t % 3600) / 60 * 60 = (t % 3600) % 60 := by omega
  simp only [traditional1FP, hourReciprocal ht, hrest, minuteReciprocal hr, hsec]
  exact traditional1_eq t

theorem v1FP_eq {t : Nat} (ht : t ≤ 2257198) : v1FP t = elapsed t := by
  have hm : t ≤ 97612918 := by omega
  simpa only [v1FP, minuteReciprocal hm, hourReciprocal ht] using subtractFields_eq t

private theorem scaledMinuteLow {t : Nat} (ht : t ≤ 2255818) :
    (t * 1193047) % 2^32 * 60 / 2^32 = t / 60 % 60 := by
  have h : t ≤ 2257198 := by omega
  have hm : t % 3600 / 60 = t / 60 % 60 := by omega
  have hlow := hourLow h
  have hscaled : 3600 * ((t * 1193047) % 2^32) = 2^32 * (t % 3600) + 1904 * t := by omega
  rw [← hm]
  apply Nat.div_eq_of_lt_le
  · omega
  · by_cases hend : t % 3600 % 60 = 59
    · have hbound : t ≤ 2255759 := by omega
      omega
    · omega

private theorem scaledSecondLow {t : Nat} (ht : t ≤ 2255818) :
    (t * 71582789) % 2^32 * 60 / 2^32 = t % 60 := by
  have h : t ≤ 97612918 := by omega
  have hlow := minuteLow h
  have hscaled : (t * 71582789) % 2^32 * 60 = 2^32 * (t % 60) + 44 * t := by omega
  rw [hscaled]
  apply Nat.div_eq_of_lt_le <;> omega

theorem v2_eq {t : Nat} (ht : t ≤ 2255818) : v2 t = elapsed t := by
  have hh : t ≤ 2257198 := by omega
  simp only [v2, elapsed, hourReciprocal hh, scaledMinuteLow ht, scaledSecondLow ht]

theorem v2Wide_eq {t : Nat} (ht : t ≤ 2255818) : v2Wide t = elapsed t := by
  have hscale (x : Nat) : 2^32 * x * 60 / 2^64 = x * 60 / 2^32 := by
    rw [Nat.mul_assoc]
    exact Nat.mul_div_mul_left (x * 60) (2^32) (by decide : 0 < 2^32)
  simpa only [v2Wide, v2, wideLow, wideHigh, hscale] using v2_eq ht

theorem v3_eq {t : Nat} (ht : t ≤ 2257198) : v3 t = elapsed t := by
  have hm : t ≤ 97612918 := by omega
  simpa only [v3, minuteReciprocal hm, hourReciprocal ht] using paddedFields_eq t

private theorem shiftedSecondLow {t : Nat} (ht : t ≤ 2257198) :
    let low := (t * 71582789) % 2^32
    low / 2^26 - low / 2^30 = t % 60 := by
  dsimp only
  have h : t ≤ 97612918 := by omega
  have hlow := minuteLow h
  have hscaled : (t * 71582789) % 2^32 * 60 = 2^32 * (t % 60) + 44 * t := by omega
  have ha : (t * 71582789) % 2^32 / 2^26 = t % 60 + (t % 60) / 15 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hb : (t * 71582789) % 2^32 / 2^30 = (t % 60) / 15 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [ha, hb]
  omega

theorem v3b_eq {t : Nat} (ht : t ≤ 2255818) : v3b t = elapsed t := by
  have h : t ≤ 2257198 := by omega
  simp only [v3b, elapsed, hourReciprocal h, scaledMinuteLow ht, shiftedSecondLow h]

theorem v3c_eq {t : Nat} (ht : t ≤ 2257198) : v3c t = elapsed t := by
  have hm : t ≤ 97612918 := by omega
  have hh : t / 60 / 60 = t / 3600 := by omega
  simp only [v3c, elapsed, hourReciprocal ht, minuteReciprocal hm, shiftedSecondLow ht]
  rw [← hh, paddedRemainder]

theorem v3Wide_eq {t : Nat} (ht : t ≤ 2257198) : v3Wide t = elapsed t := by
  simpa only [v3Wide, v3, wideHigh] using v3_eq ht

theorem v3WideB_eq {t : Nat} (ht : t ≤ 2257198) : v3WideB t = elapsed t := by
  have ha (x : Nat) : 2^32 * x / 2^58 = x / 2^26 :=
    Nat.mul_div_mul_left x (2^26) (by decide : 0 < 2^32)
  have hb (x : Nat) : 2^32 * x / 2^62 = x / 2^30 :=
    Nat.mul_div_mul_left x (2^30) (by decide : 0 < 2^32)
  simpa only [v3WideB, v3c, wideHigh, wideLow, ha, hb] using v3c_eq ht

private theorem v4MinuteBounds (r : Nat) (h : r < 3600) :
    r * 2185 < 2^32 ∧ r * 2185 / 2^17 = r / 60 := by
  constructor
  · omega
  · apply Nat.div_eq_of_lt_le <;> omega

theorem v4_eq {t : Nat} (ht : t ≤ 115199) : v4 t = elapsed t := by
  have hh : t * 37283 < 2^32 := by omega
  have hq : t * 37283 / 2^27 = t / 3600 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hr : t - t / 3600 * 3600 = t % 3600 := by omega
  obtain ⟨hm, hmq⟩ := v4MinuteBounds (t % 3600) (by omega)
  have hs : t % 3600 - (t % 3600) / 60 * 60 = (t % 3600) % 60 := by omega
  simp only [v4, Nat.mod_eq_of_lt hh, hq, hr, Nat.mod_eq_of_lt hm, hmq, hs]
  exact traditional1_eq t

end Silmaril.Proofs.Numeric.JoffeTimeOfDay
