module

public import Silmaril.Numeric.JoffeTimeOfDay.Defs
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.Arithmetic
import Init.Omega

public section

namespace Silmaril.Proofs.Numeric.JoffeTimeOfDay

open Silmaril.Numeric.JoffeTimeOfDay

/-- The hour contribution starts above all six observed minute bits. The low-word
    cast also discards a multiple of the period of these bits. -/
private theorem minuteChannel (product low scale high words : Nat) (hs : 0 < scale)
    (hword : 2^64 = scale * (64 * words)) (hp : product = scale * (64 * high) + low) :
    (product % 2^64 / scale) % 64 = (low / scale) % 64 := by
  have hsplit := Nat.div_add_mod product (2^64)
  have hq : product / scale = 64 * (words * (product / 2^64)) + product % 2^64 / scale := by
    conv => lhs; rw [← hsplit]
    rw [hword, Nat.mul_assoc, Nat.mul_assoc 64, Nat.mul_add_div hs]
  have hlow : product / scale = 64 * high + low / scale := by
    rw [hp, Nat.mul_add_div hs]
  have hq' := congrArg (· % 64) hq
  have hlow' := congrArg (· % 64) hlow
  rw [Nat.mul_add_mod] at hq' hlow'
  exact hq'.symm.trans hlow'

private theorem paddedFields_congr {t minutes : Nat} (hm : minutes % 64 = (t / 60) % 64) :
    paddedFields t minutes (t / 3600) = elapsed t := by
  rw [← paddedFields_eq t]
  unfold paddedFields
  congr 1
  · rw [Nat.add_mod minutes, Nat.add_mod (t / 60), hm]
  · have h (a : Nat) : (4 * a) % 64 = 4 * (a % 64) % 64 := by omega
    rw [Nat.add_mod t, h minutes, hm, ← h, ← Nat.add_mod]

theorem consroe1_eq {t : Nat} (ht : t ≤ 1198378) : consroe1 t = elapsed t := by
  have hh : t * (1193047 * 2^32 + 559241) / 2^64 = t / 3600 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hm : t * 559241 / 2^25 = t / 60 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · by_cases h : t / 60 = 19972 <;> omega
  unfold consroe1
  dsimp only
  rw [hh]
  apply paddedFields_congr
  rw [minuteChannel _ (t * 559241) (2^25) (t * 2386094) (2^33) (by decide) (by decide)
    (by omega), hm]

theorem consroe2_eq {t : Nat} (ht : t ≤ 41288398) : consroe2 t = elapsed t := by
  have hh : t * (2386093 * 2^42 + 71582789) / 2^75 = t / 3600 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · by_cases h : t / 3600 = 11468 <;> omega
  have hm := minuteReciprocal (by omega : t ≤ 97612918)
  unfold consroe2
  dsimp only
  rw [Nat.div_div_eq_div_mul]
  change paddedFields _ _ (t * (2386093 * 2^42 + 71582789) / 2^75) = _
  rw [hh]
  apply paddedFields_congr
  rw [minuteChannel _ (t * 71582789) (2^32) (t * 38177488) (2^26) (by decide) (by decide)
    (by omega), hm]

theorem consroeOriginal1_eq {t : Nat} (ht : t ≤ 1198378) :
    consroeOriginal1 t = elapsed t := by
  have hh : t * 0x0012345700111112 / 2^64 = t / 3600 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hm : t * 1118482 / 2^26 = t / 60 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · by_cases h : t / 60 = 19972 <;> omega
  unfold consroeOriginal1
  dsimp only
  rw [hh]
  apply paddedFields_congr
  rw [Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2^32),
    minuteChannel _ (t * 1118482) (2^26) (t * 1193047) (2^32) (by decide) (by decide)
      (by omega), hm]

theorem consroeOriginal2_eq {t : Nat} (ht : t ≤ 6100858) :
    consroeOriginal2 t = elapsed t := by
  have hh : t * 0x91a2b49800444445 / 2^75 = t / 3600 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hm : t * 4473925 / 2^28 = t / 60 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · by_cases h : t / 60 = 101680 <;> omega
  unfold consroeOriginal2
  dsimp only
  rw [Nat.div_div_eq_div_mul]
  change paddedFields _ _ (t * 0x91a2b49800444445 / 2^75) = _
  rw [hh]
  apply paddedFields_congr
  rw [Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2^32),
    minuteChannel _ (t * 4473925) (2^28) (t * 610839846) (2^30) (by decide) (by decide)
      (by omega), hm]

end Silmaril.Proofs.Numeric.JoffeTimeOfDay
