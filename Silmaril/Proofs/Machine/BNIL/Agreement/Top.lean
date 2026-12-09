module

public import Silmaril.Machine.BNIL.Agreement.Defs

namespace Silmaril.Machine.BNIL.Agreement.Proofs

private theorem bump_nat (c : UInt64) (hc : c.toNat ≤ 9) :
    (bump c).toNat = c.toNat + 1 := by
  have m (x : UInt64) : (mask 32 x).toNat = x.toNat % 2 ^ 32 := by
    change (x &&& (2 ^ 32 - 1 : Nat).toUInt64).toNat = _
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  rw [bump, m, UInt64.toNat_add, m, show (1 : UInt64).toNat = 1 by rfl]
  omega

/-- With a nonzero remaining word, reaching the tenth group requires at least
one set bit above the next `k` seven-bit groups. -/
private theorem tenth (k : Nat) (x c : UInt64) (hx : x ≠ 0) (hc : c.toNat + k = 9) :
    countGroups (k + 1) x c = 10 ↔ 128 ^ k ≤ x.toNat := by
  induction k generalizing x c with
  | zero =>
    have h : bump c = 10 := UInt64.toNat_inj.mp (by
      rw [bump_nat c (by omega)]
      change c.toNat + 1 = 10
      omega)
    have pos : 1 ≤ x.toNat := by
      rw [ne_eq, ← UInt64.toNat_inj] at hx
      change x.toNat ≠ 0 at hx
      omega
    simp [countGroups, h, pos]
  | succ k ih =>
    have next := bump_nat c (by omega)
    have step : 128 ^ (k + 1) ≤ x.toNat ↔ 128 ^ k ≤ (x >>> 7).toNat := by
      rw [Nat.pow_succ, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 128)).symm
    rw [countGroups, step]
    split
    · rename_i h
      rw [beq_iff_eq.mp h, ← UInt64.toNat_inj]
      have hp : 0 < 128 ^ k := Nat.pow_pos (by decide)
      change (bump c).toNat = 10 ↔ 128 ^ k ≤ 0
      omega
    · rename_i h
      exact ih _ _ (fun e => h (beq_iff_eq.mpr e)) (by omega)

public theorem measured_eq_ten_iff (x : UInt64) : measured x = 10 ↔ 0x8000000000000000 ≤ x := by
  by_cases h : x = 0
  · subst x
    decide
  · rw [UInt64.le_iff_toNat_le]
    exact tenth 9 x 0 h rfl

end Silmaril.Machine.BNIL.Agreement.Proofs
