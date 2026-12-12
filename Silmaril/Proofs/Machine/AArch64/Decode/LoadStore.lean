module

public import Silmaril.Machine.AArch64.Decode.Defs
public import Silmaril.Proofs.Machine.AArch64.Decode.NoneFamilies

/-!
# AArch64 decoder: proofs for every word of LDR and STR (immediate)

Proofs for `Silmaril.Machine.AArch64.Decode.Thms`: the ten diagram-form statements about
LDR and STR (immediate), five for each.

* `decode_ldr_unsigned`, `decode_ldr_post`, `decode_ldr_pre`: every LDR word decodes to its
  fields, unless it has writeback and `Rn = Rt ≠ 31`.
* `decode_ldr_post_overlap`, `decode_ldr_pre_overlap`: those words give `none`.
* `decode_str_unsigned`, `decode_str_post`, `decode_str_pre`, `decode_str_post_overlap`,
  `decode_str_pre_overlap`: the same for STR.

In each word the field `size [31:30]` is written as its two bits, `1#1 ++ sz`: bit 31 is 1
for LDR and STR (`size = 1x`), and `sz`, bit 30, chooses 32 bits (`0`) or 64 bits (`1`).
The proofs use the recipe of the header, after one more step: `sz` is split into its two
values first (`bit_cases`), which makes the bits around it one literal, so that the cuts of
`decode` reduce. The last `simp` unfolds `decodeLoadStoreOp`, the table of rows that the
three class decoders share.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Decode

open Silmaril.Machine.AArch64
open BitVec (extractLsb'_append_eq_of_le extractLsb'_append_eq_of_add_le)

/-- Every LDR (immediate) word with an unsigned offset decodes to its fields, at both data
sizes. -/
theorem decode_ldr_unsigned (sz : BitVec 1) (imm12 : BitVec 12) (rn rt : Reg) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b01#2 ++ 0b01#2 ++ imm12 ++ rn ++ rt) =
      some (.loadStoreImm (.ldr (Width.ofSf sz)) rt rn (.unsignedOffset imm12)) := by
  rcases bit_cases sz with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStoreUnsigned,
      extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
    simp [decodeLoadStoreOp]

/-- Every post-index LDR (immediate) word decodes to its fields, unless `Rn = Rt` and
`Rn ≠ 31`. -/
theorem decode_ldr_post (sz : BitVec 1) (imm9 : BitVec 9) (rn rt : Reg)
    (ok : ¬ (rn = rt ∧ rn ≠ 31#5)) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b01#2 ++ 0#1 ++ imm9 ++ 0b01#2 ++ rn ++ rt)
      = some (.loadStoreImm (.ldr (Width.ofSf sz)) rt rn (.postIndex imm9)) := by
  rcases bit_cases sz with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStorePost,
      extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
    simp [decodeLoadStoreOp, ok]

/-- Every pre-index LDR (immediate) word decodes to its fields, unless `Rn = Rt` and
`Rn ≠ 31`. -/
theorem decode_ldr_pre (sz : BitVec 1) (imm9 : BitVec 9) (rn rt : Reg)
    (ok : ¬ (rn = rt ∧ rn ≠ 31#5)) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b01#2 ++ 0#1 ++ imm9 ++ 0b11#2 ++ rn ++ rt)
      = some (.loadStoreImm (.ldr (Width.ofSf sz)) rt rn (.preIndex imm9)) := by
  rcases bit_cases sz with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStorePre,
      extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
    simp [decodeLoadStoreOp, ok]

/-- Every post-index LDR (immediate) word whose base register is also its `Rt`, and not
register 31, gives `none`. -/
theorem decode_ldr_post_overlap (sz : BitVec 1) (imm9 : BitVec 9) (r : Reg) (h : r ≠ 31#5) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b01#2 ++ 0#1 ++ imm9 ++ 0b01#2 ++ r ++ r)
      = none := by
  rcases bit_cases sz with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStorePost,
      extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
    simp [decodeLoadStoreOp, h]

/-- Every pre-index LDR (immediate) word whose base register is also its `Rt`, and not
register 31, gives `none`. -/
theorem decode_ldr_pre_overlap (sz : BitVec 1) (imm9 : BitVec 9) (r : Reg) (h : r ≠ 31#5) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b01#2 ++ 0#1 ++ imm9 ++ 0b11#2 ++ r ++ r)
      = none := by
  rcases bit_cases sz with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStorePre,
      extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
    simp [decodeLoadStoreOp, h]

/-- Every STR (immediate) word with an unsigned offset decodes to its fields, at both data
sizes. -/
theorem decode_str_unsigned (sz : BitVec 1) (imm12 : BitVec 12) (rn rt : Reg) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b01#2 ++ 0b00#2 ++ imm12 ++ rn ++ rt) =
      some (.loadStoreImm (.str (Width.ofSf sz)) rt rn (.unsignedOffset imm12)) := by
  rcases bit_cases sz with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStoreUnsigned,
      extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
    simp [decodeLoadStoreOp]

/-- Every post-index STR (immediate) word decodes to its fields, unless `Rn = Rt` and
`Rn ≠ 31`. -/
theorem decode_str_post (sz : BitVec 1) (imm9 : BitVec 9) (rn rt : Reg)
    (ok : ¬ (rn = rt ∧ rn ≠ 31#5)) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b00#2 ++ 0#1 ++ imm9 ++ 0b01#2 ++ rn ++ rt)
      = some (.loadStoreImm (.str (Width.ofSf sz)) rt rn (.postIndex imm9)) := by
  rcases bit_cases sz with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStorePost,
      extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
    simp [decodeLoadStoreOp, ok]

/-- Every pre-index STR (immediate) word decodes to its fields, unless `Rn = Rt` and
`Rn ≠ 31`. -/
theorem decode_str_pre (sz : BitVec 1) (imm9 : BitVec 9) (rn rt : Reg)
    (ok : ¬ (rn = rt ∧ rn ≠ 31#5)) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b00#2 ++ 0#1 ++ imm9 ++ 0b11#2 ++ rn ++ rt)
      = some (.loadStoreImm (.str (Width.ofSf sz)) rt rn (.preIndex imm9)) := by
  rcases bit_cases sz with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStorePre,
      extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
    simp [decodeLoadStoreOp, ok]

/-- Every post-index STR (immediate) word whose base register is also its `Rt`, and not
register 31, gives `none`. -/
theorem decode_str_post_overlap (sz : BitVec 1) (imm9 : BitVec 9) (r : Reg) (h : r ≠ 31#5) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b00#2 ++ 0#1 ++ imm9 ++ 0b01#2 ++ r ++ r)
      = none := by
  rcases bit_cases sz with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStorePost,
      extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
    simp [decodeLoadStoreOp, h]

/-- Every pre-index STR (immediate) word whose base register is also its `Rt`, and not
register 31, gives `none`. -/
theorem decode_str_pre_overlap (sz : BitVec 1) (imm9 : BitVec 9) (r : Reg) (h : r ≠ 31#5) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b00#2 ++ 0#1 ++ imm9 ++ 0b11#2 ++ r ++ r)
      = none := by
  rcases bit_cases sz with rfl | rfl <;>
  · simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStorePre,
      extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
    simp [decodeLoadStoreOp, h]

end Silmaril.Proofs.Machine.AArch64.Decode
