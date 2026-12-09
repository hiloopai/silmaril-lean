module

public import Silmaril.Formats.Car.Defs

/-! Exactness of the shared CAR varint reader on the multiformats nine-byte profile: the reader
accepts exactly the minimal encodings `writeVarint n` of values below `128 ^ fuel`. -/

public section

namespace Silmaril.Proofs.Formats.Dasl.Star

open Silmaril.Formats.Car

private theorem writeVarint_small {n : Nat} (small : n < 128) : writeVarint n = [UInt8.ofNat n] := by
  rw [writeVarint]; simp [small]

private theorem writeVarint_large {n : Nat} (large : ¬ n < 128) :
    writeVarint n = UInt8.ofNat (128 + n % 128) :: writeVarint (n / 128) := by
  rw [writeVarint]; simp [large]

/-- The reader inverts the writer below `128 ^ (fuel + 1)`. -/
theorem readVarint_writeVarint (fuel : Nat) :
    ∀ (n : Nat) (rest : Bytes), n < 128 ^ (fuel + 1) →
      readVarint (fuel + 1) (writeVarint n ++ rest) = some (n, rest) := by
  induction fuel with
  | zero =>
    intro n rest bound
    have small : n < 128 := by simpa using bound
    rw [writeVarint_small small]
    have : (UInt8.ofNat n).toNat = n := by simp; omega
    simp [readVarint, this, small]
  | succ fuel ih =>
    intro n rest bound
    by_cases small : n < 128
    · rw [writeVarint_small small]
      have : (UInt8.ofNat n).toNat = n := by simp; omega
      simp [readVarint, this, small]
    · rw [writeVarint_large small]
      have byte : (UInt8.ofNat (128 + n % 128)).toNat = 128 + n % 128 := by
        simp [UInt8.toNat_ofNat]; omega
      have tail : n / 128 < 128 ^ (fuel + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [Nat.pow_succ] using bound
      simp only [List.cons_append, readVarint, byte]
      rw [ih (n / 128) rest tail]
      have positive : n / 128 ≠ 0 := by omega
      simp [positive]
      omega

/-- A successful read is a minimal encoding of a value below `128 ^ fuel`. -/
theorem readVarint_eq (fuel : Nat) :
    ∀ (bytes rest : Bytes) (n : Nat), readVarint fuel bytes = some (n, rest) →
      n < 128 ^ fuel ∧ bytes = writeVarint n ++ rest := by
  induction fuel with
  | zero => intro bytes rest n read; simp [readVarint] at read
  | succ fuel ih =>
    intro bytes rest n read
    match bytes with
    | [] => simp [readVarint] at read
    | byte :: tl =>
      simp only [readVarint] at read
      by_cases small : byte.toNat < 128
      · simp only [small, ite_true, Option.some.injEq, Prod.mk.injEq] at read
        obtain ⟨rfl, rfl⟩ := read
        refine ⟨by have := Nat.one_le_pow fuel 128 (by decide); rw [Nat.pow_succ]; omega, ?_⟩
        rw [writeVarint_small small]
        simp
      · simp only [small, ite_false] at read
        obtain ⟨⟨t, remaining⟩, inner, read⟩ := Option.bind_eq_some_iff.mp read
        by_cases zero : t = 0
        · simp [zero] at read
        · simp only [zero, ite_false, Option.some.injEq, Prod.mk.injEq] at read
          obtain ⟨rfl, rfl⟩ := read
          obtain ⟨bound, split⟩ := ih tl remaining t inner
          have lt : byte.toNat < 256 := byte.toNat_lt
          refine ⟨?_, ?_⟩
          · rw [Nat.pow_succ]
            have : (t + 1) * 128 ≤ 128 ^ fuel * 128 := Nat.mul_le_mul_right _ bound
            omega
          · rw [writeVarint_large (by omega)]
            have div : (byte.toNat % 128 + 128 * t) / 128 = t := by omega
            have mod : (byte.toNat % 128 + 128 * t) % 128 = byte.toNat % 128 := by omega
            rw [div, mod, split]
            have same : UInt8.ofNat (128 + byte.toNat % 128) = byte := by
              apply UInt8.toNat_inj.mp
              simp [UInt8.toNat_ofNat]; omega
            simp [same]

end Silmaril.Proofs.Formats.Dasl.Star

end
