module

public import Silmaril.Machine.AArch64.Decode.Defs

/-!
# AArch64 decoder: proofs that whole families of words give `none`

Proofs for `Silmaril.Machine.AArch64.Decode.Thms` that are longer than a few lines. Each
says that every word of some family is not decoded:

* `decode_loadStoreUnsigned_not_modelled`, `decode_loadStorePost_not_modelled`,
  `decode_loadStorePre_not_modelled`: in each of the three load/store register (immediate)
  classes, every word whose `(size, VR, opc)` is not a modelled row. The modelled rows are
  `(00, 0, 01)`, LDRB; `(10, 0, 01)` and `(11, 0, 01)`, LDR; `(10, 0, 00)` and
  `(11, 0, 00)`, STR.
* `decode_loadStore_bit21_none`, `decode_loadStore_unscaled_none`,
  `decode_loadStore_unprivileged_none`: the neighbours of the post-indexed and pre-indexed
  classes, which have the same bits 29:27 and 25:24 and differ in bit 21 or in bits 11:10.
* `decode_testBranch_none`: every word with `011011` in bits 30:25, the class test and
  branch (immediate).
* `decode_hint_not_nop`: every word of the hint class but the NOP word.
* `decode_eq_nop_iff`: `decode` gives NOP for the one word `d503201f` and for no other.
* `decode_eq_brk_iff`: `decode` gives `BRK #imm16` for the one word with the fixed bits of
  BRK and `imm16` in bits 20:5, and for no other.

The first seven are in diagram form and use the recipe of the header: push each cut
through the appends, then `simp`. A test of `decode` that cuts across a field which is a
variable does not reduce that way. So the one-bit fields next to the class bits (`VR`, and
`b5` and `op` of test and branch) are split into their two values first, which makes the
bits around them one literal. For the load/store words the class bits 29:24 are written as
one group, `(0b111#3 ++ vr ++ 0b01#2)`, for the same reason. In the first three, `size`
and `opc` are then split into their four values each (`two_bit_cases`), and each of the
sixteen cases is closed from the hypothesis or from the table `decodeLoadStoreOp`.
`decode_hint_not_nop` has seven free bits and is checked by `decide` on all 128 words.
`decode_eq_nop_iff` unfolds `decode` with all its dispatchers and class decoders and splits
every test: one case gives NOP, and its test is that the word is `d503201f`. The table
`decodeLoadStoreOp` is left folded there: the split of the `match` on it is enough, since
no row gives NOP. `decode_eq_brk_iff` splits the same way: one case gives a BRK, with the
four tests on the fixed bits as hypotheses, and the word is then put together from its
fields as a number (`omega`). The other direction is the recipe of the header.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Decode

open Silmaril.Machine.AArch64

/-- A one-bit field is 0 or 1. -/
theorem bit_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  revert b; decide

/-- A two-bit field is one of its four values. -/
theorem two_bit_cases (b : BitVec 2) : b = 0b00#2 ∨ b = 0b01#2 ∨ b = 0b10#2 ∨ b = 0b11#2 := by
  revert b; decide

/-- Every word of the class load/store register (unsigned immediate) that is not in a
modelled row (LDRB, LDR, STR) gives `none`. -/
theorem decode_loadStoreUnsigned_not_modelled (size : BitVec 2) (vr : BitVec 1)
    (opc : BitVec 2) (imm12 : BitVec 12) (rn rt : Reg)
    (notModelled : ¬ (vr = 0#1 ∧ ((size = 0b00#2 ∧ opc = 0b01#2) ∨
      ((size = 0b10#2 ∨ size = 0b11#2) ∧ (opc = 0b01#2 ∨ opc = 0b00#2))))) :
    decode (size ++ (0b111#3 ++ vr ++ 0b01#2) ++ opc ++ imm12 ++ rn ++ rt) = none := by
  rcases bit_cases vr with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStoreUnsigned,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le]
    rcases two_bit_cases size with rfl | rfl | rfl | rfl <;>
    rcases two_bit_cases opc with rfl | rfl | rfl | rfl <;>
    simp_all [decodeLoadStoreOp]

/-- Every word of the class load/store register (immediate post-indexed) that is not in a
modelled row (LDRB, LDR, STR) gives `none`. -/
theorem decode_loadStorePost_not_modelled (size : BitVec 2) (vr : BitVec 1) (opc : BitVec 2)
    (imm9 : BitVec 9) (rn rt : Reg)
    (notModelled : ¬ (vr = 0#1 ∧ ((size = 0b00#2 ∧ opc = 0b01#2) ∨
      ((size = 0b10#2 ∨ size = 0b11#2) ∧ (opc = 0b01#2 ∨ opc = 0b00#2))))) :
    decode (size ++ (0b111#3 ++ vr ++ 0b00#2) ++ opc ++ 0#1 ++ imm9 ++ 0b01#2 ++ rn ++ rt)
      = none := by
  rcases bit_cases vr with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStorePost,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le]
    rcases two_bit_cases size with rfl | rfl | rfl | rfl <;>
    rcases two_bit_cases opc with rfl | rfl | rfl | rfl <;>
    simp_all [decodeLoadStoreOp]

/-- Every word of the class load/store register (immediate pre-indexed) that is not in a
modelled row (LDRB, LDR, STR) gives `none`. -/
theorem decode_loadStorePre_not_modelled (size : BitVec 2) (vr : BitVec 1) (opc : BitVec 2)
    (imm9 : BitVec 9) (rn rt : Reg)
    (notModelled : ¬ (vr = 0#1 ∧ ((size = 0b00#2 ∧ opc = 0b01#2) ∨
      ((size = 0b10#2 ∨ size = 0b11#2) ∧ (opc = 0b01#2 ∨ opc = 0b00#2))))) :
    decode (size ++ (0b111#3 ++ vr ++ 0b00#2) ++ opc ++ 0#1 ++ imm9 ++ 0b11#2 ++ rn ++ rt)
      = none := by
  rcases bit_cases vr with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStorePre,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le]
    rcases two_bit_cases size with rfl | rfl | rfl | rfl <;>
    rcases two_bit_cases opc with rfl | rfl | rfl | rfl <;>
    simp_all [decodeLoadStoreOp]

/-- Every word with `111` in bits 29:27, `00` in bits 25:24 and bit 21 set gives `none`,
whatever bits 11:10 are. -/
theorem decode_loadStore_bit21_none (size : BitVec 2) (vr : BitVec 1) (opc : BitVec 2)
    (imm9 : BitVec 9) (op2 : BitVec 2) (rn rt : Reg) :
    decode (size ++ (0b111#3 ++ vr ++ 0b00#2) ++ opc ++ 1#1 ++ imm9 ++ op2 ++ rn ++ rt)
      = none := by
  rcases bit_cases vr with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le]
    simp

/-- Every word with `111` in bits 29:27, `00` in bits 25:24 and `00` in bits 11:10 gives
`none`, whatever bit 21 is. -/
theorem decode_loadStore_unscaled_none (size : BitVec 2) (vr : BitVec 1) (opc : BitVec 2)
    (b21 : BitVec 1) (imm9 : BitVec 9) (rn rt : Reg) :
    decode (size ++ (0b111#3 ++ vr ++ 0b00#2) ++ opc ++ b21 ++ imm9 ++ 0b00#2 ++ rn ++ rt)
      = none := by
  rcases bit_cases vr with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le]
    simp

/-- Every word with `111` in bits 29:27, `00` in bits 25:24 and `10` in bits 11:10 gives
`none`, whatever bit 21 is. -/
theorem decode_loadStore_unprivileged_none (size : BitVec 2) (vr : BitVec 1)
    (opc : BitVec 2) (b21 : BitVec 1) (imm9 : BitVec 9) (rn rt : Reg) :
    decode (size ++ (0b111#3 ++ vr ++ 0b00#2) ++ opc ++ b21 ++ imm9 ++ 0b10#2 ++ rn ++ rt)
      = none := by
  rcases bit_cases vr with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le]
    simp

/-- Every word with `011011` in bits 30:25 gives `none`. Such a word is not the NOP word,
whose bits 30:25 are `101010`; that is shown first, from the cut 30:25 of both sides. -/
theorem decode_testBranch_none (b5 op : BitVec 1) (b40 : BitVec 5) (imm14 : BitVec 14)
    (rt : Reg) : decode (b5 ++ 0b011011#6 ++ op ++ b40 ++ imm14 ++ rt) = none := by
  have notNop : b5 ++ 0b011011#6 ++ op ++ b40 ++ imm14 ++ rt ≠ 0xd503201f#32 := fun e => by
    have cut := congrArg (BitVec.extractLsb' 25 6) e
    simp (disch := omega) only [BitVec.extractLsb'_append_eq_of_le,
      BitVec.extractLsb'_append_eq_of_add_le] at cut
    exact absurd cut (by decide)
  rcases bit_cases b5 with rfl | rfl <;> rcases bit_cases op with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeBranchSys, notNop,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le]
    simp

/-- Every word of the hint class other than the NOP word gives `none`. The class has
seven free bits, `CRm` and `op2`; all 128 words are checked. -/
theorem decode_hint_not_nop (crm : BitVec 4) (op2 : BitVec 3)
    (notNop : ¬ (crm = 0b0000#4 ∧ op2 = 0b000#3)) :
    decode (0b110#3 ++ 0b101#3 ++ 0b01000000110010#14 ++ crm ++ op2 ++ 0b11111#5) = none := by
  revert crm op2
  decide

/-- `decode` gives NOP exactly for the word `d503201f`. -/
theorem decode_eq_nop_iff {word : BitVec 32} :
    decode word = some .nop ↔ word = 0xd503201f#32 := by
  constructor
  · intro h
    simp only [decode, decodeDataProcReg, decodeBranchSys, decodeDataProcImm, decodeLoadStore,
      decodeAddSubShifted, decodeLogicalShifted, decodeCondBranch, decodeCondSelect, decodeRet,
      decodeCompareBranch, decodeMoveWide, decodeLoadStoreUnsigned, decodeLoadStorePost,
      decodeLoadStorePre, decodeExceptionGen, decodeAddSubImm] at h
    repeat' split at h
    all_goals first | assumption | cases h
  · rintro rfl
    decide

/-- `decode` gives `BRK #imm16` exactly for the word
`11010100001[31:21] imm16[20:5] 00000[4:0]`. From left to right: the one case of `decode`
that gives a BRK has the class test `[31:24] = 11010100` and the row test `opc = 001`,
`op2 = 000`, `LL = 00`, so every bit of the word but the sixteen of `imm16` is fixed. -/
theorem decode_eq_brk_iff (word : BitVec 32) (imm16 : BitVec 16) :
    decode word = some (.brk imm16) ↔ word = 0b11010100001#11 ++ imm16 ++ 0b00000#5 := by
  constructor
  · intro h
    simp only [decode, decodeDataProcReg, decodeBranchSys, decodeDataProcImm, decodeLoadStore,
      decodeAddSubShifted, decodeLogicalShifted, decodeCondBranch, decodeCondSelect, decodeRet,
      decodeCompareBranch, decodeMoveWide, decodeLoadStoreUnsigned, decodeLoadStorePost,
      decodeLoadStorePre, decodeExceptionGen, decodeAddSubImm] at h
    repeat' split at h
    all_goals cases h
    -- One case is left: the exception generation class with the BRK row.
    rename_i cls fields
    obtain ⟨opc, op2, ll⟩ := fields
    apply BitVec.eq_of_toNat_eq
    have a := congrArg BitVec.toNat cls
    have b := congrArg BitVec.toNat opc
    have c := congrArg BitVec.toNat op2
    have d := congrArg BitVec.toNat ll
    rw [BitVec.toNat_append, BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _),
      ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _)]
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq] at a b c d ⊢
    have := word.isLt
    omega
  · rintro rfl
    simp (disch := omega) only [decode, decodeBranchSys, decodeExceptionGen,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le]
    simp

end Silmaril.Proofs.Machine.AArch64.Decode
