module

public import Silmaril.Machine.Ghidra.Varint.Count

namespace Silmaril.Machine.Ghidra.Varint.Proofs

public theorem groups_le (k x : Nat) : groups k x ≤ k := by
  induction k generalizing x with
  | zero => simp [groups]
  | succ k ih =>
    have := ih (x / 128)
    rw [groups]
    split <;> omega

/-- If the input fits within the cap, the count is the least positive digit width. -/
private theorem groups_bounds (k x : Nat) (hx : x < 128 ^ (k + 1)) :
    let n := groups (k + 1) x
    1 ≤ n ∧ x < 128 ^ n ∧ (1 < n → 128 ^ (n - 1) ≤ x) := by
  induction k generalizing x with
  | zero =>
    have small : x < 128 := hx
    simp [groups, small]
  | succ k ih =>
    by_cases small : x < 128
    · simp [groups, small]
    · rw [Nat.pow_succ] at hx
      let m := groups (k + 1) (x / 128)
      have fits : x / 128 < 128 ^ (k + 1) := (Nat.div_lt_iff_lt_mul (by decide)).mpr hx
      obtain ⟨first, upper, lower⟩ := ih (x / 128) fits
      rw [groups, ite_eq_right small, Nat.add_comm 1]
      change 1 ≤ m + 1 ∧ x < 128 ^ (m + 1) ∧ (1 < m + 1 → 128 ^ m ≤ x)
      refine ⟨by omega, ?_, ?_⟩
      · rw [Nat.pow_succ]
        exact (Nat.div_lt_iff_lt_mul (by decide)).mp upper
      · intro _
        by_cases one : m = 1
        · rw [one, Nat.pow_one]
          omega
        · rw [show m = m - 1 + 1 by omega, Nat.pow_succ]
          exact (Nat.le_div_iff_mul_le (by decide)).mp (lower (by omega))

public theorem group_count (x : UInt64) :
    let n := (measured x).toNat
    1 ≤ n ∧ n ≤ 10 ∧ x.toNat < 128 ^ n ∧ (1 < n → 128 ^ (n - 1) ≤ x.toNat) := by
  have cap := groups_le 10 x.toNat
  have exactCount : (measured x).toNat = groups 10 x.toNat :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt cap (by decide))
  rw [exactCount]
  have fits : x.toNat < 128 ^ 10 := Nat.lt_trans x.toNat_lt (by decide)
  obtain ⟨first, upper, lower⟩ := groups_bounds 9 x.toNat fits
  exact ⟨first, cap, upper, lower⟩

public theorem measured_eq_ten_iff (x : UInt64) :
    measured x = 10 ↔ 0x8000000000000000 ≤ x := by
  rw [← UInt64.toNat_inj, UInt64.le_iff_toNat_le]
  change (measured x).toNat = 10 ↔ 128 ^ 9 ≤ x.toNat
  obtain ⟨_, cap, upper, lower⟩ := group_count x
  constructor
  · intro ten
    rw [ten] at lower
    exact lower (by decide)
  · intro high
    have exceeds : ¬ (measured x).toNat ≤ 9 := fun smaller =>
      Nat.not_lt_of_ge high (Nat.lt_of_lt_of_le upper (Nat.pow_le_pow_right (by decide) smaller))
    omega

end Silmaril.Machine.Ghidra.Varint.Proofs
