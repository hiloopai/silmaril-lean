module

public import Silmaril.Numeric.JoffeTimeOfDay.Defs
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.Arithmetic
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.WholeSeconds
import Init.Omega

public section

namespace Silmaril.Proofs.Numeric.JoffeTimeOfDay

open Silmaril.Numeric.JoffeTimeOfDay

theorem leap0_eq {t : Nat} (ht : t ≤ 86400) :
    (localLabel t).map LocalLabel.fields = some (leap0 t) := by
  rcases Nat.lt_or_eq_of_le ht with h | rfl
  · have hv := v2_eq (t := t) (by omega)
    simp [localLabel, h, leap0, Nat.ne_of_lt h, hv, LocalLabel.fields]
  · decide

theorem leap1_eq {t : Nat} (ht : t ≤ 86400) :
    (localLabel t).map LocalLabel.fields = some (leap1 t) := by
  rcases Nat.lt_or_eq_of_le ht with h | rfl
  · have hq : t / 3600 ≤ 23 := by omega
    have hm : (t + 1) * 143163919 / 2^33 = t / 60 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hh : (t + 1) * 2386065 / 2^33 = t / 3600 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [localLabel, h, LocalLabel.fields, leap1, hm, hh, subtractFields_eq]
  · decide

theorem leap2_eq {t : Nat} (ht : t ≤ 86400) :
    (localLabel t).map LocalLabel.fields = some (leap2 t) := by
  rcases Nat.lt_or_eq_of_le ht with h | rfl
  · have hq : t / 3600 ≤ 23 := by omega
    have hm : (t * 71582788 + 0x59F0) / 2^32 = t / 60 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hh : (t * 1193046 + 0x9C00) / 2^32 = t / 3600 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [localLabel, h, LocalLabel.fields, leap2, hm, hh, subtractFields_eq]
  · decide

end Silmaril.Proofs.Numeric.JoffeTimeOfDay
