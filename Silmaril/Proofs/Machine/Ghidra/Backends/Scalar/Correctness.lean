module

public import Silmaril.Machine.Ghidra.Backends.Scalar.Defs

public section

namespace Silmaril.Machine.Ghidra.Backends.Scalar.Proofs

open Varint
open Silmaril.Sail.BitVec (BinOp)

theorem unary_eq (op : Unary) (d n a : Nat) (size : n ∈ [1, 4, 8])
    (width : op.widths d n = true) (ha : a < modulus n) :
    unary op n a = op.eval n a ∧ unary op n a < modulus d := by
  unfold modulus at ha
  cases op <;> simp [Unary.widths] at width
  case COPY =>
    subst d
    exact ⟨Nat.mod_eq_of_lt ha, BitVec.isLt _⟩
  case INT_ZEXT =>
    refine ⟨Nat.mod_eq_of_lt ha, Nat.lt_of_lt_of_le (BitVec.isLt _) ?_⟩
    exact Nat.pow_le_pow_right (by decide) (by omega)
  case BOOL_NEGATE =>
    rcases width with ⟨rfl, rfl⟩
    refine ⟨?_, BitVec.isLt _⟩
    simp [unary, Unary.eval, BinOp.denote, Nat.mod_eq_of_lt ha]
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
  case INT_RIGHT =>
    subst d
    refine ⟨?_, BitVec.isLt _⟩
    simp only [binary, Binary.eval]
    split
    · simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ha]
    · rw [BitVec.ushiftRight_eq_zero (by omega)]
      simp
  all_goals obtain ⟨hd, h⟩ := width; subst d; subst m
  case INT_ADD | INT_MULT | INT_AND | INT_OR =>
    refine ⟨?_, BitVec.isLt _⟩
    simp [binary, Binary.eval, BinOp.denote, modulus, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  case INT_SUB =>
    refine ⟨?_, BitVec.isLt _⟩
    simp [binary, Binary.eval, BinOp.denote, modulus, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    congr 1
    omega
  all_goals
    refine ⟨?_, ?_⟩
    · simp [binary, Binary.eval, BitVec.toNat_eq, BitVec.slt_eq_decide, BitVec.uaddOverflow,
        modulus, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] <;> rfl
    · simp only [binary]
      split <;> decide

end Silmaril.Machine.Ghidra.Backends.Scalar.Proofs
