module

public import Silmaril.Machine.AArch64.Decode.Defs

/-!
# AArch64 decoder: proofs

Proofs for `Silmaril.Machine.AArch64.Decode.Thms` that are longer than a few lines:
`decode_addSubShifted_wellFormed`, which says that `decode` never produces the two
add/subtract forms the Decode section makes UNDEFINED (`shift = 11`, and `sf = 0` with
`imm6[5] = 1`), and the three small facts it uses.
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

/-- A decoded add/subtract (shifted register) instruction never has the ROR shift, and at
32 bits its amount is below 32. -/
theorem decode_addSubShifted_wellFormed {word : BitVec 32} {w : Width} {op : AddSubOp}
    {setFlags : Bool} {rd rn rm : Reg} {shift : ShiftType} {amount : BitVec 6}
    (h : decode word = some (.addSubShifted w op setFlags rd rn rm shift amount)) :
    shift ≠ .ror ∧ (w = .w32 → amount.toNat < 32) := by
  simp only [decode, decodeAddSubShifted, decodeCondSelect, decodeRet] at h
  split at h
  · -- Add/subtract class: the two UNDEFINED cases give `none`; the third branch is ours.
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hshift himm
        cases h
        refine ⟨decodeShift_ne_ror hshift, fun hw => toNat_lt_32_of_getLsbD_5 ?_⟩
        simpa [eq_zero_of_ofSf_eq_w32 hw] using himm
  · -- The other classes give `condSelect`, `ret` or `none`, never `addSubShifted`.
    repeat' split at h
    all_goals cases h

end Silmaril.Proofs.Machine.AArch64.Decode
