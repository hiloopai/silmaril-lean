module

public import Silmaril.Machine.AArch64.Step.Defs

/-!
# AArch64 step: proofs about the value of MOVZ

The proofs of `moveWideValue_eq_spec` and `Spec.moveWideValue_toNat` for
`Silmaril.Machine.AArch64.Step.Thms`.

`moveWideValue w imm16 hw` is the Operation section of MOVZ, `result = Zeros{};
result[pos+15:pos] = imm` with `pos = UInt(hw) << 4` (`movz.xml:102`, `:151-153`): bits,
the immediate zero-extended to the data size and shifted left. `Spec.moveWideValue w imm16
hw` is the page's text for the operands (`movz.xml:119`, `:127`, `:135`): the whole number
`imm16 * 2 ^ (16 * hw)`, as a vector of the data size.

Both proofs compare the two as natural numbers. A left shift of a vector by `k` is a
multiplication by `2 ^ k` modulo `2 ^ datasize`, and the immediate is below `2 ^ 16`, so
its zero-extension to 32 or 64 bits is the same number. Where the sixteen bits lie inside
the data size, `16 * hw + 16 ≤ datasize`, the product is below `2 ^ datasize` and nothing
wraps.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Step

open Silmaril.Machine.AArch64

/-- The two forms of the value of MOVZ are equal, at both data sizes and for every `hw`:
the shifted vector is the product modulo `2 ^ datasize`. -/
theorem moveWideValue_eq_spec (w : Width) (imm16 : BitVec 16) (hw : BitVec 2) :
    moveWideValue w imm16 hw = Spec.moveWideValue w imm16 hw := by
  apply BitVec.eq_of_toNat_eq
  have bound : imm16.toNat < 2 ^ w.bits :=
    Nat.lt_of_lt_of_le imm16.isLt (by cases w <;> decide)
  simp only [moveWideValue, Spec.moveWideValue, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt bound]

/-- Where the sixteen bits of the immediate lie inside the data size, the whole-number
value of MOVZ is the product itself: nothing wraps. -/
theorem spec_moveWideValue_toNat (w : Width) (imm16 : BitVec 16) (hw : BitVec 2)
    (fits : 16 * hw.toNat + 16 ≤ w.bits) :
    (Spec.moveWideValue w imm16 hw).toNat = imm16.toNat * 2 ^ (16 * hw.toNat) := by
  have h := imm16.isLt
  have : imm16.toNat * 2 ^ (16 * hw.toNat) < 2 ^ w.bits :=
    calc imm16.toNat * 2 ^ (16 * hw.toNat) < 2 ^ 16 * 2 ^ (16 * hw.toNat) :=
          Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
      _ = 2 ^ (16 + 16 * hw.toNat) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ w.bits := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Spec.moveWideValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]

end Silmaril.Proofs.Machine.AArch64.Step
