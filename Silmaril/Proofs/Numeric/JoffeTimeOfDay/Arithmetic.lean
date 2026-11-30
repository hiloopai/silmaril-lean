module

public import Silmaril.Numeric.JoffeTimeOfDay.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Numeric.JoffeTimeOfDay

open Silmaril.Numeric.JoffeTimeOfDay

theorem traditional1_eq (t : Nat) : traditional1 t = elapsed t := by
  have hm : (t % 3600) / 60 = t / 60 % 60 := by omega
  have hs : (t % 3600) % 60 = t % 60 := by omega
  simp [traditional1, elapsed, hm, hs]

theorem traditional3_eq (t : Nat) : traditional3 t = elapsed t := by
  have hh : t / 60 / 60 = t / 3600 := by omega
  simp [traditional3, elapsed, hh]

theorem subtractFields_eq (t : Nat) : subtractFields t (t / 60) (t / 3600) = elapsed t := by
  have hm : t / 60 - t / 3600 * 60 = t / 60 % 60 := by omega
  have hs : t - t / 60 * 60 = t % 60 := by omega
  simp [subtractFields, elapsed, hm, hs]

/-- Replace subtraction of 60 times the quotient by addition of four times it modulo 64. -/
theorem paddedRemainder (t : Nat) : (t + 4 * (t / 60)) % 64 = t % 60 := by
  have ht : t + 4 * (t / 60) = 64 * (t / 60) + t % 60 := by omega
  rw [ht, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem paddedFields_eq (t : Nat) : paddedFields t (t / 60) (t / 3600) = elapsed t := by
  have hh : t / 3600 = t / 60 / 60 := by omega
  simp only [paddedFields, elapsed, paddedRemainder]
  rw [← paddedRemainder (t / 60), ← hh]

/-- The reciprocal error accumulated per full quotient is 44. -/
theorem minuteProduct_eq (t : Nat) :
    t * 71582789 = 2^32 * (t / 60) + (44 * (t / 60) + 71582789 * (t % 60)) := by
  omega

/-- The reciprocal error accumulated per full quotient is 1904. -/
theorem hourProduct_eq (t : Nat) :
    t * 1193047 = 2^32 * (t / 3600) + (1904 * (t / 3600) + 1193047 * (t % 3600)) := by
  omega

theorem minuteReciprocal {t : Nat} (ht : t ≤ 97612918) : t * 71582789 / 2^32 = t / 60 := by
  apply Nat.div_eq_of_lt_le
  · rw [minuteProduct_eq]
    omega
  · rw [minuteProduct_eq]
    by_cases h : t / 60 = 1626881 <;> omega

theorem hourReciprocal {t : Nat} (ht : t ≤ 2257198) : t * 1193047 / 2^32 = t / 3600 := by
  apply Nat.div_eq_of_lt_le
  · rw [hourProduct_eq]
    omega
  · rw [hourProduct_eq]
    by_cases h : t / 3600 = 626 <;> omega

theorem minuteLow {t : Nat} (ht : t ≤ 97612918) :
    (t * 71582789) % 2^32 = 44 * (t / 60) + 71582789 * (t % 60) := by
  have h := minuteReciprocal ht
  rw [Nat.mod_eq_sub_mul_div, h, minuteProduct_eq]
  omega

theorem hourLow {t : Nat} (ht : t ≤ 2257198) :
    (t * 1193047) % 2^32 = 1904 * (t / 3600) + 1193047 * (t % 3600) := by
  have h := hourReciprocal ht
  rw [Nat.mod_eq_sub_mul_div, h, hourProduct_eq]
  omega

theorem wideHigh (t c : Nat) : t * (c * 2^32) / 2^64 = t * c / 2^32 := by
  rw [← Nat.mul_assoc, Nat.mul_comm (t * c)]
  exact Nat.mul_div_mul_left (t * c) (2^32) (by decide : 0 < 2^32)

theorem wideLow (t c : Nat) : (t * (c * 2^32)) % 2^64 = 2^32 * ((t * c) % 2^32) := by
  rw [← Nat.mul_assoc, Nat.mul_comm (t * c)]
  exact Nat.mul_mod_mul_left (2^32) (t * c) (2^32)

end Silmaril.Proofs.Numeric.JoffeTimeOfDay
