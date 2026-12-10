module

public import Silmaril.Logic.Lem.Library.Numbers.Thms

/-! # Signed readings of unsigned division -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Division.Proofs

private def readWord (m a : Nat) : Int :=
  if 2 * a < m then a else (a : Int) - m

/-- For a negative divisor the floor remainder is greater than the divisor
and at most zero. -/
private theorem negative (x y : Int) (hy : y < 0) :
    x = x.fdiv y * y + x.fmod y ∧ y < x.fmod y ∧ x.fmod y ≤ 0 := by
  have h := (Profile.isabelle.division_iff x y _ _ (by omega)).mp ⟨rfl, rfl⟩
  simpa only [Profile.quotient, Profile.remainder, ite_eq_right (show ¬ 0 < y by omega)] using h

/-- Except at divisor one, the unsigned quotient fits in the positive half.
A divisor in the negative half gives unsigned quotient either zero or one. -/
private theorem quotient_repr {m a b : Nat} (hm : 4 ≤ m) (ha : a < m) (hb : b < m)
    (nz : b ≠ 0) :
    readWord m (a / b) = (readWord m a).fdiv (readWord m b) ↔
      (2 * a < m ∧ 2 * b < m) ∨ b = 1 ∨ a = 0 ∨ a = b := by
  have bp : 0 < b := by omega
  by_cases one : b = 1
  · subst b
    simp [readWord, show 2 < m by omega]
  have small : 2 * (a / b) < m := by
    have := Nat.div_le_div_left (a := a) (show 2 ≤ b by omega) (by decide)
    omega
  rw [show readWord m (a / b) = ↑(a / b) from ite_eq_left small]
  by_cases pos : 2 * b < m
  · rw [show readWord m b = ↑b from ite_eq_left pos, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    by_cases hn : 2 * a < m
    · rw [show readWord m a = ↑a from ite_eq_left hn, Int.natCast_ediv]
      exact iff_of_true rfl (.inl ⟨hn, pos⟩)
    · have hx := Int.ediv_neg_of_neg_of_pos (show readWord m a < 0 by
        unfold readWord; rw [ite_eq_right hn]; omega) (show (0 : Int) < b by omega)
      omega
  have hy : readWord m b < 0 := by unfold readWord; rw [ite_eq_right pos]; omega
  have info := negative (readWord m a) (readWord m b) hy
  constructor
  · intro eq
    rw [← eq] at info
    by_cases lt : a < b
    · rw [Nat.div_eq_of_lt lt] at info
      unfold readWord at info; split at info <;> omega
    · have upper := (Nat.div_lt_iff_lt_mul bp).mpr (show a < 2 * b by omega)
      have lower := Nat.div_pos (show b ≤ a by omega) bp
      rw [show a / b = 1 by omega] at info
      unfold readWord at info; split at info <;> omega
  · intro h
    rcases (show a = 0 ∨ a = b by omega) with rfl | rfl
    · simp [readWord, show 0 < m by omega]
    · rw [Nat.div_self bp, Int.fdiv_self (by omega)]; rfl

/-- With positive divisor, changing the numerator by a modulus preserves
its remainder exactly when the divisor divides that modulus. -/
private theorem remainder_repr {m a b : Nat} (ha : a < m) (hb : b < m) (nz : b ≠ 0) :
    readWord m (a % b) = (readWord m a).fmod (readWord m b) ↔
      (2 * b < m ∧ (2 * a < m ∨ b ∣ m)) ∨ a = 0 ∨ a = b := by
  have bp : 0 < b := by omega
  by_cases pos : 2 * b < m
  · have small : 2 * (a % b) < m := by have := Nat.mod_lt a bp; omega
    rw [show readWord m (a % b) = ↑(a % b) from ite_eq_left small,
      show readWord m b = ↑b from ite_eq_left pos, Int.fmod_eq_emod_of_nonneg _ (by omega),
      Int.natCast_emod]
    by_cases hn : 2 * a < m
    · rw [show readWord m a = ↑a from ite_eq_left hn]
      exact iff_of_true rfl (.inl ⟨pos, .inl hn⟩)
    · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
        show ↑a - readWord m a = (m : Int) by unfold readWord; rw [ite_eq_right hn]; omega,
        ← Int.natCast_emod, Int.natCast_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
      simp only [pos, hn, true_and, false_or, show a ≠ 0 by omega, show a ≠ b by omega, or_false]
  have hy : readWord m b < 0 := by unfold readWord; rw [ite_eq_right pos]; omega
  have info := negative (readWord m a) (readWord m b) hy
  constructor
  · intro eq
    rw [← eq] at info
    by_cases lt : a < b
    · rw [Nat.mod_eq_of_lt lt] at info
      unfold readWord at info; split at info <;> omega
    · have h : a % b = a - b := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h, show readWord m (a - b) = ↑(a - b) from ite_eq_left (by omega)] at info
      omega
  · intro h
    rcases (show a = 0 ∨ a = b by omega) with rfl | rfl
    · simp [readWord, show 0 < m by omega]
    · simp [readWord, show 0 < m by omega]

private theorem view {w} (x : BitVec w) : x.toInt = readWord (2^w) x.toNat :=
  BitVec.toInt_eq_toNat_cond x

theorem quotient {w} (p : Profile) (x y : BitVec w) (size : 2 ≤ w) (nz : y.toInt ≠ 0) :
    (x.udiv y).toInt = p.quotient x.toInt y.toInt ↔
      (0 ≤ x.toInt ∧ 0 < y.toInt) ∨ y.toInt = 1 ∨ x.toInt = 0 ∨ x = y := by
  have m : 4 ≤ 2^w := Nat.pow_le_pow_right (n := 2) (by decide) size
  have a := x.isLt
  have b := y.isLt
  have yn : y.toNat ≠ 0 := by rw [view] at nz; unfold readWord at nz; split at nz <;> omega
  rw [show p.quotient x.toInt y.toInt = x.toInt.fdiv y.toInt by
    cases p <;> simp [Profile.quotient, nz]]
  rw [view, view, view, (wordDivision x y).1, quotient_repr m a b yn, ← BitVec.toNat_inj]
  unfold readWord; split <;> split <;> omega

theorem remainder {w} (p : Profile) (x y : BitVec w) (nz : y.toInt ≠ 0) :
    (x.umod y).toInt = p.remainder x.toInt y.toInt ↔
      (0 < y.toInt ∧ (0 ≤ x.toInt ∨ y.toNat ∣ 2^w)) ∨ x.toInt = 0 ∨ x = y := by
  have a := x.isLt
  have b := y.isLt
  have yn : y.toNat ≠ 0 := by rw [view] at nz; unfold readWord at nz; split at nz <;> omega
  rw [show p.remainder x.toInt y.toInt = x.toInt.fmod y.toInt by
    cases p <;> simp [Profile.remainder, nz]]
  rw [view, view, view, (wordDivision x y).2, remainder_repr a b yn, ← BitVec.toNat_inj]
  unfold readWord; split <;> split <;> omega

end Silmaril.Logic.Lem.Library.Numbers.Division.Proofs
