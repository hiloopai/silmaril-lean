module

public import Silmaril.Numeric.JoffeTimeOfDay.Defs
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.Arithmetic
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.WholeSeconds
import Init.Omega

public section

namespace Silmaril.Proofs.Numeric.JoffeTimeOfDay

open Silmaril.Numeric.JoffeTimeOfDay

theorem ms1_eq {t : Nat} (ht : t < 2257199000) : ms1 t = elapsedSubsecond 1000 t := by
  have hs : t / 1000 ≤ 2257198 := by omega
  simp only [ms1, elapsedSubsecond, v3_eq hs]

theorem ms2_eq {t : Nat} (ht : t < 2^32) : ms2 t = elapsedSubsecond 1000 t := by
  have hs : t * 274877907 / 2^38 = t / 1000 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hm : t * 1172812403 / 2^46 = t / 1000 / 60 := by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_eq_of_lt_le <;> omega
  have hh : t * 2501999793 / 2^53 = t / 1000 / 3600 := by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_eq_of_lt_le <;> omega
  have hr : t - t / 1000 * 1000 = t % 1000 := by omega
  simp only [ms2, elapsedSubsecond, hs, hm, hh, hr, subtractFields_eq]

end Silmaril.Proofs.Numeric.JoffeTimeOfDay
