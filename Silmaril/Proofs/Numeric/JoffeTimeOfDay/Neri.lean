module

public import Silmaril.Numeric.JoffeTimeOfDay.Defs
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.Arithmetic
import Init.Omega

public section

namespace Silmaril.Proofs.Numeric.JoffeTimeOfDay

open Silmaril.Numeric.JoffeTimeOfDay

private theorem minuteResidual {t : Nat} (ht : t ≤ 97612918) :
    (t * 71582789) % 2^32 / 71582789 = t % 60 := by
  rw [minuteLow ht]
  apply Nat.div_eq_of_lt_le <;> omega

private theorem hourResidual {t : Nat} (ht : t ≤ 2257198) :
    (t * 1193047) % 2^32 / 1193047 = t % 3600 := by
  rw [hourLow ht]
  apply Nat.div_eq_of_lt_le <;> omega

private theorem residualReciprocal {x : Nat} (hx : x < 2^32) :
    x * 4026531799 / 2^58 = x / 71582789 := by
  have hr : 71582789 * (x * 4026531799) =
      2^58 * x + 17895667 * x := by omega
  apply Nat.div_eq_of_lt_le <;> omega

theorem neri_eq {t : Nat} (ht : t ≤ 97612918) : neri t = elapsed t := by
  have hm : t / 60 ≤ 97612918 := by omega
  have hh : t / 60 / 60 = t / 3600 := by omega
  simp only [neri, minuteReciprocal ht, minuteReciprocal hm, minuteResidual ht, minuteResidual hm]
  rw [hh]
  rfl

theorem neriFP_eq {t : Nat} (ht : t ≤ 97612918) : neriFP t = elapsed t := by
  simp only [neriFP, residualReciprocal (Nat.mod_lt _ (by decide : 0 < 2^32))]
  exact neri_eq ht

theorem neriOriginal_eq {t : Nat} (ht : t ≤ 2257198) : neriOriginal t = elapsed t := by
  have hr : t % 3600 ≤ 97612918 := by omega
  simp only [neriOriginal, hourReciprocal ht, hourResidual ht, minuteReciprocal hr, minuteResidual hr]
  exact traditional1_eq t

end Silmaril.Proofs.Numeric.JoffeTimeOfDay
