module

public import Silmaril.Machine.AArch64.Decode.Defs

/-!
# AArch64 decoder: proofs

Proofs for `Silmaril.Machine.AArch64.Decode.Thms` that are longer than a few lines:

* `decode_addSubShifted_wellFormed`: `decode` never produces the two add/subtract forms the
  Decode section makes UNDEFINED (`shift = 11`, and `sf = 0` with `imm6[5] = 1`).
* `decode_logicalShifted_wellFormed`: `decode` never produces the logical (shifted register)
  form the Decode section makes UNDEFINED (`sf = 0` with `imm6[5] = 1`).
* `decode_moveWide_wellFormed`: `decode` never produces the move wide form the Decode
  section makes UNDEFINED (`sf = 0` with `hw[1] = 1`).
* `decode_loadStoreImm_wellFormed`: `decode` never produces the form of LDRB, LDR or STR
  that is CONSTRAINED UNPREDICTABLE (writeback with `Rn = Rt` and `Rn ≠ 31`).

All four unfold `decode`, its four dispatchers and all class decoders, and split every
test. Every case whose result is `none` or another constructor closes by itself; the cases
left are those of the class decoder in question, with the tests that led there as
hypotheses. So the proofs do not depend on the order of the tests. The table
`decodeLoadStoreOp` of the load/store rows is not unfolded: the `match` on its result is
split, and that is enough, since the overlap test is the same for every row. The four small
facts they use come first.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Decode

open Silmaril.Machine.AArch64

/-- Only `shift = 11` decodes to ROR (Arm's `DecodeShift`). -/
theorem decodeShift_ne_ror {s : BitVec 2} (h : s ≠ 0b11#2) : decodeShift s ≠ .ror := by
  revert s; decide

/-- Only `sf = 0` gives the 32-bit data size. -/
theorem eq_zero_of_ofSf_eq_w32 {sf : BitVec 1} (h : Width.ofSf sf = .w32) :
    sf = 0#1 := by
  revert sf; decide

/-- A 6-bit value with bit 5 clear is below 32. -/
theorem toNat_lt_32_of_getLsbD_5 {x : BitVec 6} (h : x.getLsbD 5 = false) : x.toNat < 32 := by
  revert x; decide

/-- A 2-bit value with bit 1 clear is below 2. -/
theorem toNat_lt_2_of_getLsbD_1 {x : BitVec 2} (h : x.getLsbD 1 = false) : x.toNat < 2 := by
  revert x; decide

/-- A decoded add/subtract (shifted register) instruction never has the ROR shift, and at
32 bits its amount is below 32. -/
theorem decode_addSubShifted_wellFormed {word : BitVec 32} {w : Width} {op : AddSubOp}
    {setFlags : Bool} {rd rn rm : Reg} {shift : ShiftType} {amount : BitVec 6}
    (h : decode word = some (.addSubShifted w op setFlags rd rn rm shift amount)) :
    shift ≠ .ror ∧ (w = .w32 → amount.toNat < 32) := by
  simp only [decode, decodeDataProcReg, decodeBranchSys, decodeDataProcImm, decodeLoadStore,
    decodeAddSubShifted, decodeLogicalShifted, decodeCondBranch, decodeCondSelect, decodeRet,
    decodeCompareBranch, decodeMoveWide, decodeLoadStoreUnsigned, decodeLoadStorePost,
    decodeLoadStorePre, decodeExceptionGen, decodeAddSubImm] at h
  repeat' split at h
  all_goals cases h
  -- One case is left: the add/subtract class with neither UNDEFINED test true.
  rename_i hshift himm
  exact ⟨decodeShift_ne_ror hshift, fun hw => toNat_lt_32_of_getLsbD_5
    (by simpa [eq_zero_of_ofSf_eq_w32 hw] using himm)⟩

/-- A decoded logical (shifted register) instruction has, at 32 bits, an amount below 32.
Nothing is said about the shift: all four are allowed, ROR too. -/
theorem decode_logicalShifted_wellFormed {word : BitVec 32} {w : Width}
    {op : LogicalShiftedOp} {rd rn rm : Reg} {shift : ShiftType} {amount : BitVec 6}
    (h : decode word = some (.logicalShifted w op rd rn rm shift amount)) :
    w = .w32 → amount.toNat < 32 := by
  simp only [decode, decodeDataProcReg, decodeBranchSys, decodeDataProcImm, decodeLoadStore,
    decodeAddSubShifted, decodeLogicalShifted, decodeCondBranch, decodeCondSelect, decodeRet,
    decodeCompareBranch, decodeMoveWide, decodeLoadStoreUnsigned, decodeLoadStorePost,
    decodeLoadStorePre, decodeExceptionGen, decodeAddSubImm] at h
  repeat' split at h
  all_goals cases h
  -- One case is left: the logical class, the UNDEFINED test false and the ORR test true.
  rename_i himm _
  exact fun hw => toNat_lt_32_of_getLsbD_5 (by simpa [eq_zero_of_ofSf_eq_w32 hw] using himm)

/-- A decoded 32-bit MOVZ has `hw` below 2: its shift is 0 or 16 (`movz.xml:97`). -/
theorem decode_moveWide_wellFormed {word : BitVec 32} {w : Width} {op : MoveWideOp}
    {rd : Reg} {imm16 : BitVec 16} {hw : BitVec 2}
    (h : decode word = some (.moveWide w op rd imm16 hw)) : w = .w32 → hw.toNat < 2 := by
  simp only [decode, decodeDataProcReg, decodeBranchSys, decodeDataProcImm, decodeLoadStore,
    decodeAddSubShifted, decodeLogicalShifted, decodeCondBranch, decodeCondSelect, decodeRet,
    decodeCompareBranch, decodeMoveWide, decodeLoadStoreUnsigned, decodeLoadStorePost,
    decodeLoadStorePre, decodeExceptionGen, decodeAddSubImm] at h
  repeat' split at h
  all_goals cases h
  -- One case is left: the move wide class, the UNDEFINED test false and `opc = 10`.
  rename_i himm _
  exact fun hw => toNat_lt_2_of_getLsbD_1 (by simpa [eq_zero_of_ofSf_eq_w32 hw] using himm)

/-- A decoded LDRB, LDR or STR with writeback never has its base register as its `Rt`,
unless that register is 31 (`ldrb_imm.xml:290`, `ldr_imm_gen.xml:365`,
`str_imm_gen.xml:358`). -/
theorem decode_loadStoreImm_wellFormed {word : BitVec 32} {op : LoadStoreOp} {rt rn : Reg}
    {index : IndexMode} (h : decode word = some (.loadStoreImm op rt rn index)) :
    (∀ imm12, index ≠ .unsignedOffset imm12) → ¬ (rn = rt ∧ rn ≠ 31#5) := by
  simp only [decode, decodeDataProcReg, decodeBranchSys, decodeDataProcImm, decodeLoadStore,
    decodeAddSubShifted, decodeLogicalShifted, decodeCondBranch, decodeCondSelect, decodeRet,
    decodeCompareBranch, decodeMoveWide, decodeLoadStoreUnsigned, decodeLoadStorePost,
    decodeLoadStorePre, decodeExceptionGen, decodeAddSubImm] at h
  repeat' split at h
  all_goals cases h
  -- Three cases are left, one for each class: unsigned offset, post-index, pre-index.
  · exact fun notUnsigned => absurd rfl (notUnsigned _)
  · rename_i ok _; exact fun _ => ok
  · rename_i ok _; exact fun _ => ok

end Silmaril.Proofs.Machine.AArch64.Decode
