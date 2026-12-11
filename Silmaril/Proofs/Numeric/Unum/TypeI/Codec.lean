module

public import Silmaril.Numeric.Unum.TypeI.Defs

/-! Splitting and joining the six fields of a Type I word. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeI

open Silmaril.Numeric.Unum.TypeI

private theorem high (a : Nat) {b c : Nat} (h : c < b) : (a * b + c) / b = a := by
  rw [Nat.mul_comm a b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]

private theorem low (a : Nat) {b c : Nat} (h : c < b) : (a * b + c) % b = c := by
  rw [Nat.mul_comm a b, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

private theorem read_bit (s : Bool) : (s.toNat == 1) = s := by cases s <;> rfl

theorem unpack_pack {E : Env} (x : Word E) : Word.unpack? E x.pack = some x := by
  have hw := x.hw
  have ht := x.ht
  have w : x.w - 1 < 2 ^ E.es := by omega
  have t : x.t - 1 < 2 ^ E.fs := by omega
  simp only [Word.unpack?, Word.pack, high _ t, low _ t, high _ w, low _ w,
    Nat.sub_add_cancel ht.1, Nat.sub_add_cancel hw.1, high _ x.ubit.toNat_lt,
    low _ x.ubit.toNat_lt, high _ x.hf, low _ x.hf, high _ x.he, low _ x.he,
    x.sign.toNat_lt, ↓reduceIte, read_bit]

private theorem write_bit {n : Nat} (h : n < 2) : (n == 1).toNat = n := by
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> rfl

private theorem join_fields (n b : Nat) : n / b * b + n % b = n := by
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem pack_unpack {E : Env} {n : Nat} {x : Word E}
    (h : Word.unpack? E n = some x) : x.pack = n := by
  simp only [Word.unpack?] at h
  split at h
  · rename_i hs
    cases h
    simp only [Word.pack, write_bit hs, write_bit (Nat.mod_lt _ Nat.zero_lt_two),
      Nat.add_sub_cancel, join_fields]
  · contradiction

private theorem append_lt {a m b n : Nat} (ha : a < m) (hb : b < n) :
    a * n + b < m * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right n ha)

theorem pack_lt {E : Env} (x : Word E) : x.pack < 2 ^ x.width := by
  have hw := x.hw
  have ht := x.ht
  simp only [Word.pack, Word.width, Nat.pow_add, Nat.pow_one]
  exact append_lt (append_lt (append_lt (append_lt (append_lt x.sign.toNat_lt x.he)
    x.hf) x.ubit.toNat_lt) (by omega)) (by omega)

end Silmaril.Proofs.Numeric.Unum.TypeI
