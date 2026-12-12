module

public import Silmaril.Machine.AArch64.Step.Defs

/-!
# AArch64 step: proofs about the immediate of ADD (immediate)

The proofs of `addSubImmValue_eq_spec` and `Spec.addSubImmValue_toNat` for
`Silmaril.Machine.AArch64.Step.Thms`.

`addSubImmValue w imm12 shift12` is the Decode line
`let imm : bits(24) = if sh == '0' then Zeros{12}::imm12 else imm12::Zeros{12};`
(`add_addsub_imm.xml:113`) and the Operation line
`let operand2 : bits(datasize) = ZeroExtend{}(imm);` (`:189`): bits, a 24-bit concatenation
zero-extended to the data size. `Spec.addSubImmValue w imm12 shift12` is the page's text for
the operands (`add_addsub_imm.xml:138`, `:143-161`): the whole number `imm12`, times 4096
with `LSL #12`, as a vector of the data size.

Both proofs compare the two as natural numbers. `imm12 :: Zeros{12}` is `imm12` shifted
left by 12 bit positions, which is `imm12 * 4096`, and `Zeros{12} :: imm12` is `imm12`.
Either number is below `2 ^ 24`, so the zero-extension to 32 or 64 bits is the same number
and nothing wraps.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Step

open Silmaril.Machine.AArch64

/-- The two forms of the immediate of ADD (immediate) are equal, at both data sizes and for
both values of `shift12`. -/
theorem addSubImmValue_eq_spec (w : Width) (imm12 : BitVec 12) (shift12 : Bool) :
    addSubImmValue w imm12 shift12 = Spec.addSubImmValue w imm12 shift12 := by
  apply BitVec.eq_of_toNat_eq
  cases shift12 <;>
    simp [addSubImmValue, Spec.addSubImmValue, BitVec.toNat_append, Nat.shiftLeft_eq]

/-- As a number, the whole-number immediate of ADD (immediate) is `imm12`, times 4096 when
`shift12`: at most `4095 * 4096`, which is below `2 ^ 32`, so nothing wraps. -/
theorem spec_addSubImmValue_toNat (w : Width) (imm12 : BitVec 12) (shift12 : Bool) :
    (Spec.addSubImmValue w imm12 shift12).toNat =
      if shift12 then imm12.toNat * 4096 else imm12.toNat := by
  have h := imm12.isLt
  have bound : (if shift12 then imm12.toNat * 4096 else imm12.toNat) < 2 ^ w.bits := by
    cases w <;> cases shift12 <;> simp [Width.bits] <;> omega
  simp only [Spec.addSubImmValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

end Silmaril.Proofs.Machine.AArch64.Step
