module

public import Silmaril.Machine.AArch64.Step.Defs

/-!
# AArch64 step: proofs about the offset and the access of a load or a store

The proofs of `IndexMode.offset_eq_spec`, `loadWidth_eq` and `storeWidth_eq` for
`Silmaril.Machine.AArch64.Step.Thms`. Each compares a piece that the runner computes as the
pseudocode does with the form the rules of `Silmaril.Machine.AArch64.Rel.Defs` state.

* **The offset.** `IndexMode.offset index scale` is the Decode line of the form: for the
  unsigned offset `LSL(ZeroExtend{64}(imm12), scale)` (`ldr_imm_gen.xml:300`,
  `str_imm_gen.xml:294`; for LDRB with 0 in place of `scale`, `ldrb_imm.xml:243`), and
  `SignExtend{}(imm9)` for pre-index and post-index. `Spec.indexOffset bytes index` is the
  number `bytes * imm12`, or `imm9` as a signed number. With `bytes = 2 ^ scale` the two
  are equal: a left shift of a 64-bit vector by `scale` is a multiplication by `2 ^ scale`
  modulo `2 ^ 64`, and `BitVec.signExtend` is `BitVec.ofInt` of the signed value by
  definition.
* **The access.** `loadWidth` and `storeWidth` pick 4 or 8 bytes by cases on the width. The
  rules state the byte count as `w.bits / 8`, Arm's `bytes = size DIV 8`
  (`shared_pseudocode.xml:16659`), and carry the value through its number
  (`BitVec.ofNat … value.toNat`), so that a `BitVec (8 * (w.bits / 8))` and a
  `BitVec w.bits` never have to be the same type. For each of the two widths `w.bits / 8`
  computes to 4 or 8, and a vector is the vector of its own number.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Step

open Silmaril.Machine.AArch64
open Silmaril.Process (Memory)

/-- The two forms of the offset of a load or a store are equal, for each of the three
forms and every scale, with the byte count `2 ^ scale`. -/
theorem indexMode_offset_eq_spec (index : IndexMode) (scale : Nat) :
    index.offset scale = Spec.indexOffset (2 ^ scale) index := by
  cases index with
  | unsignedOffset imm12 =>
    apply BitVec.eq_of_toNat_eq
    simp [IndexMode.offset, Spec.indexOffset, Nat.shiftLeft_eq, Nat.mul_comm]
  | preIndex imm9 => rfl
  | postIndex imm9 => rfl

/-- The runner's read at the data size is the read of `w.bits / 8` bytes, with the value
carried through its number. -/
theorem loadWidth_eq (memory : Memory) (address : BitVec 64) (w : Width) :
    loadWidth memory address w =
      (load memory address (w.bits / 8)).map fun value => BitVec.ofNat w.bits value.toNat := by
  cases w
  · show load memory address 4 =
      (load memory address 4).map fun value => BitVec.ofNat 32 value.toNat
    cases load memory address 4 <;> simp
  · show load memory address 8 =
      (load memory address 8).map fun value => BitVec.ofNat 64 value.toNat
    cases load memory address 8 <;> simp

/-- The runner's write at the data size is the write of `w.bits / 8` bytes of the value,
carried through its number. -/
theorem storeWidth_eq (memory : Memory) (address : BitVec 64) (w : Width)
    (value : BitVec w.bits) :
    storeWidth memory address w value =
      store memory address (w.bits / 8) (BitVec.ofNat (8 * (w.bits / 8)) value.toNat) := by
  cases w
  · show store memory address 4 value = store memory address 4 (BitVec.ofNat 32 value.toNat)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · show store memory address 8 value = store memory address 8 (BitVec.ofNat 64 value.toNat)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Silmaril.Proofs.Machine.AArch64.Step
