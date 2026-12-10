module

public import Silmaril.Numeric.Unum.TypeIII.Defs
import Silmaril.Proofs.Numeric.Unum.TypeIII.Posit
import Silmaril.Proofs.Numeric.Unum.TypeIII.Value

/-! Exact conversion by zero extension at the least significant end (§6.1). -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeIII

open Silmaril.Numeric.Unum.TypeIII

private def pad (f : Fields) : Fields := ⟨f.regime, f.suffixBits + 1, f.suffix * 2⟩

private theorem pad_value (f : Fields) (s : Bool) : (pad f).value s = f.value s := by
  have he : (pad f).exponent = f.exponent := by
    simp only [Fields.exponent, Fields.fractionBits, pad]
    match f.suffixBits with
    | 0 => simp; omega
    | 1 => simp
    | m + 2 =>
      simp only [show m + 2 + 1 - 2 = m + 1 by omega, Nat.add_sub_cancel,
        show 2 - (m + 2 + 1) = 0 by omega, show 2 - (m + 2) = 0 by omega,
        pow_succ, Nat.mul_div_mul_right _ _ (by decide : 0 < 2)]
  have hf : (pad f).fraction = f.fraction := by
    simp only [Fields.fraction, Fields.numerator, Fields.fractionBits, pad]
    match f.suffixBits with
    | 0 | 1 => simp [Nat.mod_one]
    | m + 2 =>
      simp only [show m + 2 + 1 - 2 = m + 1 by omega, Nat.add_sub_cancel,
        pow_succ, Nat.mul_mod_mul_right, Nat.cast_mul, Nat.cast_ofNat]
      exact mul_div_mul_right _ _ (by decide)
  apply Dyadic.toRat_inj.mp
  rw [value_eq, value_eq, hf]
  simp only [Fields.scale, he, show (pad f).regime = f.regime from rfl]

/-- A new zero either supplies the missing terminator or extends the suffix.
All-zero payloads are exceptional and are handled separately. -/
private theorem scan_step (ones : Bool) (b u : Nat) (hu : u < 2 ^ b)
    (h : ones = true ∨ u ≠ 0) :
    let f := Fields.scan ones b u
    let g := Fields.scan ones (b + 1) (u * 2)
    g = f ∨ g = pad f := by
  induction b generalizing u with
  | zero =>
    have : u = 0 := by omega
    subst u
    simp at h
    subst ones
    exact .inl rfl
  | succ b ih =>
    rw [Nat.pow_succ] at hu
    rw [Fields.scan.eq_2 ones u b, Fields.scan.eq_2 ones (u * 2) (b + 1), Nat.pow_succ]
    by_cases hl : u < 2 ^ b
    · simp only [hl, show u * 2 < 2 ^ b * 2 by omega, ↓reduceIte]
      cases ones
      · rcases ih u hl h with hg | hg <;> simp [hg, pad]
      · exact .inr rfl
    · simp only [hl, show ¬ u * 2 < 2 ^ b * 2 by omega, ↓reduceIte, ← Nat.mul_sub_right_distrib]
      cases ones
      · exact .inr rfl
      · rcases ih (u - 2 ^ b) (by omega) (.inl rfl) with hg | hg <;> simp [hg, pad]

private theorem read_step (b u : Nat) (hu : u < 2 ^ (b + 1)) (h : u ≠ 0) (s : Bool) :
    (Fields.read (b + 1) (u * 2)).value s = (Fields.read b u).value s := by
  rw [Nat.pow_succ] at hu
  unfold Fields.read
  rw [Nat.pow_succ]
  by_cases hl : u < 2 ^ b
  · rw [ite_eq_left (by omega : u * 2 < 2 ^ b * 2), ite_eq_left hl]
    rcases scan_step false b u hl (.inr h) with hg | hg <;> simp [hg, pad_value]
  · rw [ite_eq_right (by omega : ¬ u * 2 < 2 ^ b * 2), ite_eq_right hl,
      ← Nat.mul_sub_right_distrib]
    rcases scan_step true b (u - 2 ^ b) (by omega) (.inl rfl) with hg | hg <;> simp [hg, pad_value]

private theorem read_widen (b u : Nat) (hu : u < 2 ^ (b + 1)) (h : u ≠ 0) (s : Bool) (k : Nat) :
    (Fields.read (b + k) (u * 2 ^ k)).value s = (Fields.read b u).value s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hv : u * 2 ^ k < 2 ^ (b + k + 1) := by
      rw [show b + k + 1 = b + 1 + k by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos _)
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, read_step _ _ hv (by simp [h]), ih]

variable {n : Nat}

theorem bits_widen (p : Posit n) (k : Nat) : (p.widen k).bits.toNat = p.bits.toNat * 2 ^ k := by
  apply Nat.mod_eq_of_lt
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right p.bits.isLt (Nat.two_pow_pos _)

theorem decode_widen (p : Posit n) (k : Nat) : (p.widen k).decode = p.decode := by
  have hn := p.valid
  have hpow : 2 ^ (n + k - 1) = 2 ^ (n - 1) * 2 ^ k := by
    rw [show n + k - 1 = n - 1 + k by omega, pow_add]
  have hs : (p.widen k).signBit = p.signBit := by
    simp only [Posit.signBit, bits_widen, hpow, Nat.mul_le_mul_right_iff (Nat.two_pow_pos k)]
  have hp : (p.widen k).payload = p.payload * 2 ^ k := by
    simp only [Posit.payload, hs, bits_widen, hpow, ← Nat.mul_sub_right_distrib, ite_mul]
  simp only [Posit.decode, hs, hp]
  by_cases hz : p.payload = 0
  · simp [hz]
  · have hu : p.payload < 2 ^ (n - 2 + 1) := by
      rw [show n - 2 + 1 = n - 1 by omega]; exact payload_lt p
    simp [hz, Posit.fields, hp, show n + k - 2 = n - 2 + k by omega, read_widen _ _ hu hz]

end Silmaril.Proofs.Numeric.Unum.TypeIII
