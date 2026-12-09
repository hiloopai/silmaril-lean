module

public import Silmaril.Machine.X86.SailAdd8.Defs

/-! Arithmetic and parity identities for the three register ADD fragments. -/

namespace Silmaril.Proofs.Machine.X86.SailAdd8

open Silmaril.Machine.X86.SailAdd8
open Silmaril.X86 (Byte ConcreteFlags)
open Silmaril.X86.Ext

private theorem parity_shina (r : Byte) : shinaParity r = parityN r := by
  simp only [shinaParity, parityN, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

private theorem parity_tiny (r : Byte) : tinyParity r 8 = parityN r := by
  simp only [tinyParity, Bool.true_xor, Bool.not_xor, parityN]

private theorem parity_count (r : Byte) (n : Nat) :
    (countOnes r n % 2 == 0) = tinyParity r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [countOnes, tinyParity, ← ih]
    cases r.getLsbD n
    · simp
    · apply Bool.eq_iff_iff.mpr
      simp
      omega

private theorem carry_wide (x y : Byte) :
    (x.setWidth 9 + y.setWidth 9).msb = decide (256 ≤ x.toNat + y.toNat) := by
  rw [BitVec.msb_eq_decide]
  apply decide_eq_decide.mpr
  bv_omega

private theorem adjust_wide (x y : Byte) :
    ((x.setWidth 4).setWidth 5 + (y.setWidth 4).setWidth 5).msb =
      decide (16 ≤ x.toNat % 16 + y.toNat % 16) := by
  rw [BitVec.msb_eq_decide]
  apply decide_eq_decide.mpr
  bv_omega

private theorem zero_wide (r : Byte) : (r.setWidth 9 - 1#9).msb = (r == 0#8) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.msb_eq_decide, decide_eq_true_eq, beq_iff_eq]
  bv_omega

private theorem overflow_signed (x y : Byte) :
    (!(x.msb ^^ y.msb) && ((x + y).msb ^^ x.msb)) =
      decide (x.toInt + y.toInt < -128 ∨ 128 ≤ x.toInt + y.toInt) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.msb_eq_decide,
    decide_eq_true_eq, BitVec.toInt]
  by_cases a : 128 ≤ x.toNat <;> by_cases b : 128 ≤ y.toNat <;> simp [a, b] <;> bv_omega

public theorem shina_eq_rems (cl al : Byte) : shina cl al = rems cl al := by
  have sum : BitVec.ofNat 8 (cl.toNat + al.toNat) = cl + al := rfl
  simp only [shina, rems, sum, carry_wide, adjust_wide, zero_wide, overflow_signed,
    parity_count, parity_tiny, parity_shina]

public theorem tiny_flags (cl al : Byte) (af : Bool) :
    (tiny cl al af).flags =
      { (shina cl al).flags with carry := (shina cl al).flags.adjust, adjust := af } := by
  have signs : ∀ a b r : Bool, ((a == b) && (r != a)) = (!(a ^^ b) && (r ^^ a)) := by
    decide
  simp only [tiny, shina, adjust_wide, zero_wide, parity_tiny, parity_shina, signs]
  rfl

public theorem tiny_eq_shina_iff (cl al : Byte) (af : Bool) :
    tiny cl al af = shina cl al ↔ AgreementDomain cl al af := by
  have obs : ∀ a b : Observation, a = b ↔ a.value = b.value ∧ a.flags = b.flags := by
    intro a b
    cases a; cases b; simp
  rw [obs, tiny_flags]
  simp only [shina, tiny, carry_wide, adjust_wide, AgreementDomain, ConcreteFlags.mk.injEq,
    true_and, and_true, eq_comm]

private theorem carry_ext (x y : Byte) :
    addCarryN x y = decide (256 ≤ x.toNat + y.toNat) := by
  have h : BitVec.carry 8 x y false = decide (256 ≤ x.toNat + y.toNat) := by
    simp [BitVec.carry_width]
  rw [← h, BitVec.carry_succ 7]
  simp only [addCarryN, BitVec.msb_or, BitVec.msb_and, BitVec.msb_not,
    BitVec.msb_add]
  simp only [BitVec.msb_eq_getLsbD_last, Nat.reduceSub]
  cases x.getLsbD 7 <;> cases y.getLsbD 7 <;> cases BitVec.carry 7 x y false <;> rfl

private theorem adjust_ext (x y : Byte) :
    addAdjustN x y = decide (16 ≤ x.toNat % 16 + y.toNat % 16) := by
  change addAdjustN x y = BitVec.carry 4 x y false
  simp only [addAdjustN, BitVec.getLsbD_xor, BitVec.getLsbD_add (by decide : 4 < 8)]
  cases x.getLsbD 4 <;> cases y.getLsbD 4 <;> cases BitVec.carry 4 x y false <;> rfl

private theorem overflow_ext (x y : Byte) :
    addOverflowN x y = (!(x.msb ^^ y.msb) && ((x + y).msb ^^ x.msb)) := by
  simp only [addOverflowN, BitVec.msb_and, BitVec.msb_xor]
  cases x.msb <;> cases y.msb <;> cases (x + y).msb <;> rfl

public theorem shina_flags_eq_addFlagsN (cl al : Byte) :
    (shina cl al).flags.toFlags = addFlagsN cl al := by
  simp only [shina, ConcreteFlags.toFlags, addFlagsN, isZeroN, carry_wide, adjust_wide,
    zero_wide, parity_shina, carry_ext, adjust_ext, overflow_ext]

end Silmaril.Proofs.Machine.X86.SailAdd8
