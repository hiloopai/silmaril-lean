module

public import Silmaril.Machine.AArch64.Step.Defs

/-!
# AArch64 step: proofs about the branch offset of B.cond

The proofs of `branchOffset_eq_spec` and `Spec.branchOffset_toInt` for
`Silmaril.Machine.AArch64.Step.Thms`.

`branchOffset imm19` is the Decode line of B.cond, `SignExtend{}(imm19::'00')`
(`b_cond.xml:68`): bits. `Spec.branchOffset imm19` is the page's sentence "encoded as
"imm19" times 4" (`b_cond.xml:160`): the whole number `4 * imm19`, with `imm19` read as a
signed number. Both proofs compare signed values. A signed 19-bit number lies between
`-2^18` and `2^18 - 1`, so four times it lies between `-2^20` and `2^20 - 4`: it fits in 21
bits, which is what appending `'00'` gives, and in 64 bits, so nothing wraps.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Step

open Silmaril.Machine.AArch64

/-- The signed value of the whole-number offset is `imm19`, read as a signed number, times
4: the 64-bit vector holds the product without wrapping. -/
theorem spec_branchOffset_toInt (imm19 : BitVec 19) :
    (Spec.branchOffset imm19).toInt = 4 * imm19.toInt := by
  have lower := @BitVec.le_two_mul_toInt 19 imm19
  have upper := @BitVec.two_mul_toInt_lt 19 imm19
  rw [Spec.branchOffset, BitVec.toInt_ofInt, Int.bmod_def]
  omega

/-- The offset the Decode section computes with bits, `SignExtend{}(imm19::'00')`, is the
whole-number offset `4 * imm19`. Both sides are compared as signed numbers: appending two
zero bits multiplies the signed value by 4, and the sign extension to 64 bits keeps it. -/
theorem branchOffset_eq_spec (imm19 : BitVec 19) :
    branchOffset imm19 = Spec.branchOffset imm19 := by
  apply BitVec.eq_of_toInt_eq
  have lower := @BitVec.le_two_mul_toInt 19 imm19
  have upper := @BitVec.two_mul_toInt_lt 19 imm19
  rw [branchOffset, Spec.branchOffset, BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_ofInt, BitVec.toInt_append, ite_eq_right (by decide),
    show (0b00#2 : BitVec 2).toNat = 0 from rfl, Int.bmod_def]
  omega

end Silmaril.Proofs.Machine.AArch64.Step
