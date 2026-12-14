module

public import Silmaril.Wasm.Execution.ForthSource.Spec

/-! # The VM's mask and shift invert the little-endian base-16 encoding. -/

namespace Silmaril.Wasm.Execution.ForthSource.Proofs

private theorem digit_bounds (o : Op) : 0 < o.digit ∧ o.digit < 16 := by
  cases o <;> simp [Op.digit]
  omega

private theorem size (ops : List Op) : digits ops < 16 ^ ops.length := by
  induction ops with
  | nil => decide
  | cons o os ih =>
    have := digit_bounds o
    simp only [digits, List.length_cons, Nat.pow_succ]
    omega

private theorem pack_nat (ops : List Op) (h : ops.length ≤ 8) :
    (pack ops).toNat = digits ops := by
  have h' : digits ops < 16 ^ 8 :=
    Nat.lt_of_lt_of_le (size ops) (Nat.pow_le_pow_right (by decide) h)
  exact Nat.mod_eq_of_lt h'

private theorem word_digit (op : Op) :
    ForthVM.word (BitVec.ofNat 32 op.digit) = op.target := by
  cases op with
  | dup | drop | swap | add | sub | mul => rfl
  | lit n =>
    have all : ∀ i : Fin 8, ForthVM.word (BitVec.ofNat 32 (Op.lit i).digit) = (Op.lit i).target :=
      by decide
    exact all n

public theorem unpack_pack (ops : List Op) (h : ops.length ≤ 8) (k : Nat) (hk : ops.length ≤ k) :
    ForthVM.unpack k (pack ops) = ops.map Op.target := by
  induction ops generalizing k with
  | nil => cases k <;> rfl
  | cons o os ih =>
    have hs : os.length < 8 := h
    cases k with
    | zero => cases hk
    | succ k =>
      have bounds := digit_bounds o
      have encoded := pack_nat _ h
      have nz : pack (o :: os) ≠ 0 := by
        intro he
        rw [he, digits] at encoded
        change 0 = _ at encoded
        omega
      have low : ForthVM.digit (pack (o :: os)) = BitVec.ofNat 32 o.digit := by
        apply BitVec.eq_of_toNat_eq
        change (pack (o :: os)).toNat &&& (2 ^ 4 - 1) = o.digit % 2 ^ 32
        rw [Nat.and_two_pow_sub_one_eq_mod, encoded, digits]
        omega
      have high : ForthVM.remaining (pack (o :: os)) = pack os := by
        apply BitVec.eq_of_toNat_eq
        change (pack (o :: os)).toNat >>> 4 = (pack os).toNat
        rw [Nat.shiftRight_eq_div_pow, encoded, digits, pack_nat os (by omega)]
        omega
      rw [ForthVM.unpack, ite_eq_right nz, low, word_digit, high, ih (by omega) k (by simpa using hk)]
      rfl

end Silmaril.Wasm.Execution.ForthSource.Proofs
