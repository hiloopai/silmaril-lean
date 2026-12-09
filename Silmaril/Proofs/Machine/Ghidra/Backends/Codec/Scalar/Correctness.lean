module

public import Silmaril.Machine.Ghidra.Backends.Codec.Scalar.Defs

public section

namespace Silmaril.Machine.Ghidra.Backends.Codec.Scalar.Proofs

open Varint.Codec
open Silmaril.Sail.BitVec (BinOp)

theorem unary_eq (op : Unary) (d n a : Nat) (size : n ∈ [1, 4, 8])
    (width : op.widths d n = true) (ha : a < modulus n) :
    unary op d n a = op.eval d n a ∧ unary op d n a < modulus d := by
  unfold modulus at ha
  cases op <;> simp [Unary.widths] at width
  case COPY =>
    subst d
    exact ⟨Nat.mod_eq_of_lt ha, BitVec.isLt _⟩
  case INT_ZEXT =>
    refine ⟨?_, BitVec.isLt _⟩
    simp only [unary, Unary.eval, BitVec.zeroExtend]
    rw [BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  case INT_SEXT =>
    refine ⟨?_, BitVec.isLt _⟩
    simp only [unary, Unary.eval, BitVec.toNat_signExtend,
      BitVec.toNat_setWidth_of_le (show 8 * n ≤ 8 * d by omega),
      BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, decide_eq_true_eq]
    simp at size
    have half : modulus n / 2 = 2 ^ (8 * n - 1) := by
      rcases size with rfl | rfl | rfl <;> decide
    simp only [half]
    unfold modulus
    split <;> split <;> omega
  case BOOL_NEGATE =>
    rcases width with ⟨rfl, rfl⟩
    constructor
    · simp [unary, Unary.eval, BitVec.toNat_eq, Nat.mod_eq_of_lt ha]
    · simp only [unary]
      split <;> decide
  case POPCOUNT =>
    subst d
    refine ⟨rfl, Nat.lt_of_le_of_lt (BitVec.toNat_cpop_le _) ?_⟩
    simp at size
    simp [modulus]
    omega

theorem binary_eq (op : Binary) (d n m a b : Nat)
    (width : op.widths d n m = true) (ha : a < modulus n) (hb : b < modulus m) :
    binary op n a b = op.eval n a b ∧ binary op n a b < modulus d := by
  unfold modulus at ha hb
  cases op <;> simp [Binary.widths] at width
  case INT_LEFT | INT_RIGHT =>
    subst d
    simp only [binary, Binary.eval]
    split
    · refine ⟨?_, BitVec.isLt _⟩
      simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, modulus, Nat.mod_eq_of_lt ha]
    · exact ⟨rfl, Nat.two_pow_pos _⟩
  case BOOL_OR =>
    rcases width with ⟨⟨rfl, rfl⟩, rfl⟩
    constructor
    · simp [binary, Binary.eval, BitVec.toNat_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    · simp only [binary]
      split <;> decide
  all_goals obtain ⟨hd, h⟩ := width; subst d; subst m
  case INT_ADD | INT_MULT | INT_AND | INT_OR | INT_XOR =>
    refine ⟨?_, BitVec.isLt _⟩
    simp [binary, Binary.eval, BinOp.denote, modulus, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  case INT_SUB =>
    refine ⟨?_, BitVec.isLt _⟩
    simp [binary, Binary.eval, BinOp.denote, modulus, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    congr 1
    omega
  all_goals
    refine ⟨?_, ?_⟩
    · simp [binary, Binary.eval, BitVec.toNat_eq, BitVec.slt_eq_decide, BitVec.ult_eq_decide,
        BitVec.uaddOverflow, modulus, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] <;> rfl
    · simp only [binary]
      split <;> decide

end Silmaril.Machine.Ghidra.Backends.Codec.Scalar.Proofs
