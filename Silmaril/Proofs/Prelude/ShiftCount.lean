module

public import Silmaril.Prelude.ShiftCount.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.ShiftCount

open Silmaril.Prelude.ShiftCount

theorem increments_eq (s v : Nat) :
    increments s v = if v / radix s = 0 then 0 else 1 + increments s (v / radix s) := by
  rw [increments]
  split <;> simp_all

theorem increments_le_iff (s v k : Nat) : increments s v ≤ k ↔ v < radix s ^ (k + 1) := by
  have pos : 0 < radix s := Nat.two_pow_pos (s + 1)
  induction k generalizing v with
  | zero =>
    rw [increments_eq, Nat.zero_add, Nat.pow_one]
    by_cases h : v / radix s = 0
    · simp [h, (Nat.div_eq_zero_iff_lt pos).mp h]
    · have outside : ¬ v < radix s := fun lt => h ((Nat.div_eq_zero_iff_lt pos).mpr lt)
      simp [h, outside]
  | succ k ih =>
    rw [increments_eq, Nat.pow_succ, ← Nat.div_lt_iff_lt_mul pos]
    by_cases h : v / radix s = 0
    · simp [h, Nat.pow_pos pos]
    · simp only [h, ite_false]
      have step := ih (v / radix s)
      omega

end Silmaril.Proofs.Prelude.ShiftCount
