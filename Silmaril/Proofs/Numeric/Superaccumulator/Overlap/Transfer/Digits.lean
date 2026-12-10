module

public import Silmaril.Numeric.Superaccumulator.Overlap.Transfer.Defs
import Silmaril.Numeric.Superaccumulator.Overlap.Packed.Thms
import Silmaril.Numeric.Superaccumulator.Buffered.Thms

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Transfer

open Silmaril.Numeric.Superaccumulator Silmaril.Numeric.Superaccumulator.Buffered
open Silmaril.Numeric.Superaccumulator.Overlap Silmaril.Numeric.Superaccumulator.Overlap.Transfer

variable {b : Batch} {i f r : Nat}

theorem fractions_exact (h : b.Rep i f) : fractions b i = f := by
  rw [← fractions_eq h, fractions, Batch.fractions, ← Nat.mul_assoc,
    BitVec.ofNat_mul, BitVec.ofNat_mul]

theorem halves_spec (h : b.Rep i f) :
    let p := halves b i
    p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 33 ∧ p.1 + 2 ^ 32 * p.2 = b.coefficient i := by
  have hc := h.1
  have hf := h.2.1
  unfold limit at hc
  simp only [halves, fractions_exact h, coefficient_eq h, leading]
  split <;> omega

theorem digits_eq (h : b.Rep i f) (hr : r < 32) : digits b i r = b.limbs i r := by
  let d := 2 ^ (32 - r)
  let s := 2 ^ r
  let p := halves b i
  have hd : 2 ^ 1 ≤ d := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : 0 < s := Nat.pow_pos (by decide)
  have hds : d * s = 2 ^ 32 := by
    unfold d s
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have masked (n : Nat) : n % d * s + s ≤ 2 ^ 32 := by
    rw [← Nat.succ_mul, ← hds]
    exact Nat.mul_le_mul_right s (Nat.mod_lt _ (by omega))
  have aligned (n : Nat) : n % d * s + 2 ^ 32 * (n / d) = n * s := by
    rw [← hds, Nat.mul_right_comm d, ← Nat.add_mul, Nat.mod_add_div]
  obtain ⟨hl, _, he⟩ := halves_spec h
  have small : p.1 / d < s := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
    rw [Nat.mul_comm, hds]
    exact hl)
  let t := digits b i r
  have hlo : t.lo < 2 ^ 32 := by
    change p.1 % d * s < 2 ^ 32
    have := masked p.1
    omega
  have hmid : t.mid < 2 ^ 32 := by
    change p.1 / d + p.2 % d * s < 2 ^ 32
    have := masked p.2
    omega
  have eq : t.lo + 2 ^ 32 * (t.mid + 2 ^ 32 * t.hi) = b.coefficient i * 2 ^ r := by
    change p.1 % d * s + 2 ^ 32 * (p.1 / d + p.2 % d * s + 2 ^ 32 * (p.2 / d)) =
      b.coefficient i * s
    rw [Nat.add_assoc, aligned, Nat.mul_add, ← Nat.add_assoc, aligned, ← he]
    unfold p
    ring
  obtain ⟨hl', hm', _, eq'⟩ := limbs_spec h hr
  change t = b.limbs i r
  generalize t = a at *
  generalize b.limbs i r = c at *
  cases a
  cases c
  simp only [Limbs.mk.injEq] at *
  omega

theorem placement (h : b.Rep i f) :
    let j := keyShift i / 32
    let t := digits b i (keyShift i % 32)
    radix ^ j * (signed (negative i) t.lo + radix * signed (negative i) t.mid) +
      radix ^ (j + 1) * (radix * signed (negative i) t.hi) = b.grid i := by
  have he := limbs_place h (keyShift i)
  rw [← digits_eq h (by omega)] at he
  have hh := congrArg (fun n : Nat => (n : Int)) he
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul] at hh
  simp only [Batch.grid, align, signed, pow_succ, radix]
  split <;> simp only [neg_mul, ← hh] <;> ring

end Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Transfer
