module

public import Silmaril.Machine.AArch64.Decode.Defs
import Silmaril.Proofs.Machine.AArch64.Decode.LoadStore
import Silmaril.Proofs.Machine.AArch64.Decode.NoneFamilies
import Silmaril.Proofs.Machine.AArch64.Decode.WellFormed

/-!
# AArch64 decoder: what `decode` gives for given words and for whole classes

* **Field helpers.** `Width.ofSf_zero`, `Width.ofSf_one` (`datasize = 32 << UInt(sf)`),
  `AddSubOp.ofOp_zero`, `AddSubOp.ofOp_one`, `CompareBranchOp.ofOp_zero`,
  `CompareBranchOp.ofOp_one`, and `decodeShift_lsl`, `decodeShift_lsr`, `decodeShift_asr`,
  `decodeShift_ror` (Arm's `DecodeShift`).
* **Fixture words.** `decode_2b010000`, `decode_5a9f3000`, `decode_d65f03c0`,
  `decode_6b01001f`, `decode_5400008b`, `decode_6b02001f`, `decode_1a82d000`,
  `decode_2a0103e0`, `decode_aa0003e1`, `decode_cb000020`, `decode_39400001`,
  `decode_340000c1`, `decode_38401c22`, `decode_35ffffe2`, `decode_d2800000`: all fifteen
  words of the pinned listing `tools/aarch64-difftest/fixtures/pinned/words.txt` decode.
  The last five are the two LDRB words, the CBZ, the CBNZ and the MOVZ of `strlen`.
* **Non-zero shifts.** `decode_8b020c20`, `decode_6b857c83`, `decode_ab48fce6`,
  `decode_8b008000`, including the largest 32-bit amount (31) and a 64-bit amount of 32.
* **Conditional branches.** `decode_54ffffe0`, `decode_54fffdcd` (backward: `imm19` is
  negative as a signed number), `decode_54000000` (offset 0), `decode_5400002e` (AL).
* **ORR.** `decode_aa020023`, `decode_2a020023` (three different registers, at both data
  sizes), `decode_aa021020`, `decode_aac20c20`, `decode_2a427c20`, `decode_2a821020` (LSL,
  ROR, LSR by the largest 32-bit amount, and ASR), `decode_2a02003f` (register 31 as the
  destination).
* **LDRB (immediate).** `decode_38401422`, `decode_385ffc22`, `decode_38500423`,
  `decode_384ff423`, `decode_385ff483` (post-index and pre-index, with the largest and the
  smallest `imm9`), `decode_39600020`, `decode_397ffc20`, `decode_39400ce5` (unsigned
  offset, with the top bit of `imm12` set), `decode_394003e0`, `decode_394017e0`,
  `decode_396003e0`, `decode_38410fe0`, `decode_384017e0` (register 31 as the base),
  `decode_384017ff`, `decode_38401fff` (registers 31 and 31 with writeback),
  `decode_3940001f` (register 31 as the target), `decode_39400021` (`Rn = Rt` without
  writeback).
* **CBZ and CBNZ.** `decode_b4000003`, `decode_b4000001`, `decode_b500009e`,
  `decode_b5000043`, `decode_3400007f`, `decode_b5ffffbf`, `decode_b5ffffff`,
  `decode_34000021`, `decode_34000001`, `decode_35000001`, `decode_35ffff62`: both
  instructions at both data sizes, forward and backward, and register 31.
  `decode_3400201f`, `decode_b480001f`, `decode_b57ffffe`, `decode_b4ffffff`: offsets that
  are not small, among them the largest forward and the largest backward one.
* **MOVZ.** `decode_52824681`, `decode_52a24681`, `decode_d2e24681`, `decode_52900021`,
  `decode_52b00021`, `decode_d2900021`, `decode_d2d00021`, `decode_d2f00021`,
  `decode_d2c00022`, `decode_d2ffffe2`, `decode_d28000bf`, `decode_52bfffff`,
  `decode_d297dde0`, `decode_d2b00021`: every `hw` that each data size allows (0 and 1 at
  32 bits, 0 to 3 at 64 bits), and register 31.
* **NOP.** `decode_d503201f`.
* **BRK.** `decode_d4207d00`, `decode_d4200000`, `decode_d43fffe0`: the immediates 1000, 0
  and `0xFFFF`, the smallest and the largest.
* **ADD (immediate).** `decode_910043e0`, `decode_910043ff` (register 31 as the source, and
  as both registers), `decode_91000400`, `decode_11000420` (both data sizes),
  `decode_910003fd` (the alias MOV (to/from SP)), `decode_91400400` (`sh = 1`),
  `decode_110007ff` (32-bit, with register 31 as both registers).
* **LDR and STR (immediate).** `decode_f9400001`, `decode_b9400001`, `decode_f9000001`,
  `decode_b9000001` (LDR and STR at both data sizes, unsigned offset 0), `decode_f9400401`,
  `decode_b9400801`, `decode_f90007e1` (an offset of 8 bytes: `imm12` is 1 at 64 bits and 2
  at 32 bits), `decode_f8408401`, `decode_f84107fe`, `decode_b81fc422` (post-index),
  `decode_f81f0ffe`, `decode_b8004c22`, `decode_b85fcc22` (pre-index, with a negative
  `imm9`), `decode_f940001f`, `decode_f900001f` (register 31 as `Rt`), `decode_f84107ff`,
  `decode_f81f0fff` (registers 31 and 31 with writeback), `decode_f9600001` (the top bit of
  `imm12` set), `decode_f8408c01` (pre-index at 64 bits).
* **Words that give `none`.** `decode_0bc00000`, `decode_ebc10000`, `decode_0b008000`
  (add/subtract UNDEFINED), `decode_0b200000` (extended register, not modelled),
  `decode_7a9f3000`, `decode_5a9f3800` (conditional select UNALLOCATED),
  `decode_5a9f3400`, `decode_1a82d400` (CSNEG, CSINC: not modelled), `decode_d65f03c1`
  (branch register UNALLOCATED), `decode_d61f03c0` (BR: not modelled), `decode_2a028020`
  (logical UNDEFINED), `decode_0a010000`, `decode_0a210000`, `decode_2a2103e0`,
  `decode_4a010000`, `decode_4a210000`, `decode_6a010000`, `decode_6a210000` (AND, BIC,
  ORN, EOR, EON, ANDS, BICS, the seven instructions of the logical class that are not
  modelled, one word each), `decode_5400009b` (BC.cond: not modelled), `decode_38401c21`,
  `decode_38401421` (LDRB with writeback and `Rn = Rt ≠ 31`: CONSTRAINED UNPREDICTABLE),
  `decode_38401001`, `decode_38400801` (LDURB, LDTRB: other classes), `decode_39000001`,
  `decode_38001401`, `decode_39c00001`, `decode_39800001`, `decode_38c01c01`,
  `decode_79400001`, `decode_3d400001` (STRB, LDRSB, LDRH and a SIMD&FP load, other rows of
  the load/store register (immediate) classes: not modelled), `decode_3607ffe0` (TBZ:
  another class), `decode_92800000`, `decode_f2800020` (MOVN, MOVK: not modelled),
  `decode_52c00000` (move wide UNDEFINED), `decode_32800000`, `decode_b2800000` (move wide
  UNALLOCATED), `decode_d503203f`, `decode_d5032fff`, `decode_d503241f`, `decode_d503233f`,
  `decode_d503281f` (other hint words: not modelled), `decode_d503201e` (the NOP word with
  one bit changed), `decode_78401c22`, `decode_3c401c22`, `decode_38001c22`,
  `decode_38801422` (LDRH, a SIMD&FP load, STRB and LDRSB with writeback: other rows of the
  pre-indexed and post-indexed classes), `decode_38601c22` (the pre-index LDRB word with
  bit 21 set: unallocated), `decode_38616801` (LDRB with a register offset: another class),
  `decode_37000001` (TBNZ: another class), `decode_d4000001`, `decode_d4400000` (SVC, HLT:
  the exception generation class, not modelled), `decode_d4200001`, `decode_d4200004` (the
  word of `BRK #0` with `LL = 01` and with `op2 = 001`: unallocated), `decode_d10043ff`,
  `decode_b1000400`, `decode_7100041f` (SUB, ADDS and SUBS (immediate): not modelled),
  `decode_91800000` (bit 23 set: another class), `decode_b9800001`, `decode_f9800000`,
  `decode_b9c00001` (LDRSW, PRFM and an unallocated row, the neighbours of LDR in `opc`),
  `decode_bd400001`, `decode_fd000001` (SIMD&FP LDR and STR, `VR = 1`), `decode_f8401001`
  (LDUR: another class), `decode_f8408400`, `decode_b85fcc21`, `decode_b8004c21` (LDR and
  STR with writeback and `Rn = Rt ≠ 31`: CONSTRAINED UNPREDICTABLE), `decode_fc408401` (a
  SIMD&FP LDR with post-index, `VR = 1`), `decode_f8608c01` (the pre-index LDR word with
  bit 21 set: another class).
* **Diagram form.** For every word written as its encoding diagram with free fields:
  `decode_addSubShifted_shift_eq_three` and `decode_addSubShifted_w32_imm6_high` (the two
  UNDEFINED cases of add/subtract give `none`), `decode_addSubShifted_w64`,
  `decode_addSubShifted_w32` (every other add/subtract word decodes to its fields),
  `decode_orr_w32_imm6_high` (the UNDEFINED case of ORR gives `none`), `decode_orr_w64`,
  `decode_orr_w32` (every other ORR word decodes to its fields),
  `decode_logicalShifted_not_orr` (every word of the logical class that is not an ORR word
  gives `none`), `decode_bCond`,
  `decode_bcCond_none` (every B.cond word decodes to its fields, and every BC.cond word
  gives `none`), `decode_csel`, `decode_csinv`, `decode_ret`, `decode_compareBranch` (every
  word of the class compare and branch decodes to its fields), `decode_movz_w64`,
  `decode_movz_w32` (every MOVZ word that is not UNDEFINED decodes to its fields),
  `decode_moveWide_w32_hw_high` (the UNDEFINED case of move wide gives `none`),
  `decode_moveWide_not_movz` (every word of the move wide class that is not a MOVZ word
  gives `none`), `decode_ldrb_unsigned`, `decode_ldrb_post`, `decode_ldrb_pre` (every LDRB
  word decodes to its fields, unless it has writeback and `Rn = Rt ≠ 31`),
  `decode_ldrb_post_overlap`, `decode_ldrb_pre_overlap` (those words give `none`),
  `decode_ldr_unsigned`, `decode_ldr_post`, `decode_ldr_pre`, `decode_ldr_post_overlap`,
  `decode_ldr_pre_overlap`, `decode_str_unsigned`, `decode_str_post`, `decode_str_pre`,
  `decode_str_post_overlap`, `decode_str_pre_overlap` (the same five for LDR and for STR,
  each at both data sizes), `decode_brk` (every BRK word decodes to its immediate),
  `decode_exceptionGen_not_brk` (every other word of the exception generation class gives
  `none`), `decode_addImm` (every ADD (immediate) word decodes to its fields),
  `decode_addSubImm_not_add` (every other word of the add/subtract (immediate) class gives
  `none`).
* **Families that give `none`.** `decode_loadStoreUnsigned_not_modelled`,
  `decode_loadStorePost_not_modelled`, `decode_loadStorePre_not_modelled`: in each of the
  three load/store register (immediate) classes, every word that is not in a row of LDRB,
  LDR or STR. `decode_loadStore_bit21_none`, `decode_loadStore_unscaled_none`,
  `decode_loadStore_unprivileged_none`: the neighbours of the post-indexed and pre-indexed
  classes, with bit 21 set or with `00` or `10` in bits 11:10. `decode_testBranch_none`:
  every word of the class test and branch (immediate), TBZ and TBNZ. `decode_hint_not_nop`:
  every word of the hint class but the NOP word. `decode_eq_nop_iff`: `decode` gives NOP
  for the word `d503201f` and for no other word. `decode_eq_brk_iff`: `decode` gives
  `BRK #imm16` for the word `0xD4200000 | imm16 << 5` and for no other word.
* **Well-formed results.** `decode_addSubShifted_wellFormed`: a decoded add/subtract
  instruction never has the ROR shift, and at 32 bits its amount is below 32.
  `decode_logicalShifted_wellFormed`: a decoded logical (shifted register) instruction has,
  at 32 bits, an amount below 32; its shift may be ROR. `decode_moveWide_wellFormed`: a
  decoded 32-bit MOVZ has `hw` below 2. `decode_loadStoreImm_wellFormed`: a decoded LDRB,
  LDR or STR with writeback never has its base register as its `Rt`, unless that register
  is 31.

The field helpers are `@[simp]`. The concrete words are checked by `decide`. The
diagram-form proofs push each `extractLsb'` cut through the appends with
`BitVec.extractLsb'_append_eq_of_le` and `BitVec.extractLsb'_append_eq_of_add_le`, side
conditions by `omega`, then finish with `simp`. (With `BitVec.extractLsb'_append_eq_ite`,
as in the RV64 decoder, `simp` exceeds its step limit on the ten-field add/subtract
words.) Each names `decode`, the dispatcher of the word's group and the class decoder.
The two cases of an LDRB with writeback and `Rn = Rt ≠ 31` are two theorems: one statement
for both forms exceeds the step limit of `simp`. The proofs for the load/store classes
name the table `decodeLoadStoreOp` in the last `simp`. The proofs of the four
well-formedness theorems are in `Silmaril.Proofs.Machine.AArch64.Decode.WellFormed`, those
of the families that give `none` in `Silmaril.Proofs.Machine.AArch64.Decode.NoneFamilies`,
and those of the diagram forms of LDR and STR in
`Silmaril.Proofs.Machine.AArch64.Decode.LoadStore`.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

/-! ## Field helpers -/

/-- `sf = 0`: 32-bit. -/
@[simp] theorem Width.ofSf_zero : Width.ofSf 0#1 = .w32 := rfl
/-- `sf = 1`: 64-bit. -/
@[simp] theorem Width.ofSf_one : Width.ofSf 1#1 = .w64 := rfl
/-- `op = 0`: ADD, ADDS. -/
@[simp] theorem AddSubOp.ofOp_zero : AddSubOp.ofOp 0#1 = .add := rfl
/-- `op = 1`: SUB, SUBS. -/
@[simp] theorem AddSubOp.ofOp_one : AddSubOp.ofOp 1#1 = .sub := rfl
/-- `op = 0`: CBZ. -/
@[simp] theorem CompareBranchOp.ofOp_zero : CompareBranchOp.ofOp 0#1 = .cbz := rfl
/-- `op = 1`: CBNZ. -/
@[simp] theorem CompareBranchOp.ofOp_one : CompareBranchOp.ofOp 1#1 = .cbnz := rfl
/-- `DecodeShift('00') = ShiftType_LSL`. -/
@[simp] theorem decodeShift_lsl : decodeShift 0b00#2 = .lsl := rfl
/-- `DecodeShift('01') = ShiftType_LSR`. -/
@[simp] theorem decodeShift_lsr : decodeShift 0b01#2 = .lsr := rfl
/-- `DecodeShift('10') = ShiftType_ASR`. -/
@[simp] theorem decodeShift_asr : decodeShift 0b10#2 = .asr := rfl
/-- `DecodeShift('11') = ShiftType_ROR`. -/
@[simp] theorem decodeShift_ror : decodeShift 0b11#2 = .ror := rfl

/-! ## Fixture words -/

/-- `ADDS W0, W0, W1` (`sat_add_u32`). -/
theorem decode_2b010000 :
    decode 0x2b010000#32 = some (.addSubShifted .w32 .add true 0#5 0#5 1#5 .lsl 0#6) := by
  decide

/-- `CSINV W0, W0, WZR, CC` (`sat_add_u32`). -/
theorem decode_5a9f3000 :
    decode 0x5a9f3000#32 = some (.condSelect .w32 .csinv 0#5 0#5 31#5 0b0011#4) := by
  decide

/-- `RET` (X30) (all three fixtures). -/
theorem decode_d65f03c0 : decode 0xd65f03c0#32 = some (.ret 30#5) := by decide

/-- `CMP W0, W1`, that is `SUBS WZR, W0, W1` (`clamp_i32`). -/
theorem decode_6b01001f :
    decode 0x6b01001f#32 = some (.addSubShifted .w32 .sub true 31#5 0#5 1#5 .lsl 0#6) := by
  decide

/-- `B.LT` to the address 16 bytes after the instruction (`clamp_i32`): `cond = 1011` and
`imm19 = 4`, and `4 * 4 = 16`. -/
theorem decode_5400008b : decode 0x5400008b#32 = some (.bCond 0b1011#4 4#19) := by decide

/-- `CMP W0, W2` (`clamp_i32`). -/
theorem decode_6b02001f :
    decode 0x6b02001f#32 = some (.addSubShifted .w32 .sub true 31#5 0#5 2#5 .lsl 0#6) := by
  decide

/-- `CSEL W0, W0, W2, LE` (`clamp_i32`). -/
theorem decode_1a82d000 :
    decode 0x1a82d000#32 = some (.condSelect .w32 .csel 0#5 0#5 2#5 0b1101#4) := by
  decide

/-- `MOV W0, W1`, that is `ORR W0, WZR, W1` (`clamp_i32`). -/
theorem decode_2a0103e0 :
    decode 0x2a0103e0#32 = some (.logicalShifted .w32 .orr 0#5 31#5 1#5 .lsl 0#6) := by
  decide

/-- `MOV X1, X0`, that is `ORR X1, XZR, X0` (`strlen`). -/
theorem decode_aa0003e1 :
    decode 0xaa0003e1#32 = some (.logicalShifted .w64 .orr 1#5 31#5 0#5 .lsl 0#6) := by
  decide

/-- `SUB X0, X1, X0` (`strlen`). -/
theorem decode_cb000020 :
    decode 0xcb000020#32 = some (.addSubShifted .w64 .sub false 0#5 1#5 0#5 .lsl 0#6) := by
  decide

/-- `LDRB W1, [X0]` (`strlen`): unsigned offset 0, base X0, target W1. -/
theorem decode_39400001 :
    decode 0x39400001#32 = some (.loadStoreImm .ldrb 1#5 0#5 (.unsignedOffset 0#12)) := by
  decide

/-- `CBZ W1` to the address 24 bytes after the instruction (`strlen`): `imm19 = 6`, and `4 *
6 = 24`. Its bits 28:24 are `10100`, as for B.cond, and its bits 31:29 are `001` where the
conditional branch class has `010`: it is in the class compare and branch (immediate). -/
theorem decode_340000c1 :
    decode 0x340000c1#32 = some (.compareBranch .w32 .cbz 1#5 6#19) := by
  decide

/-- `LDRB W2, [X1, #1]!` (`strlen`): pre-index, `imm9 = 1`. -/
theorem decode_38401c22 :
    decode 0x38401c22#32 = some (.loadStoreImm .ldrb 2#5 1#5 (.preIndex 1#9)) := by
  decide

/-- `CBNZ W2` to the address 4 bytes before the instruction (`strlen`): `imm19 = 0x7FFFF`,
which is `-1` as a signed 19-bit number, and `4 * -1 = -4`. -/
theorem decode_35ffffe2 :
    decode 0x35ffffe2#32 = some (.compareBranch .w32 .cbnz 2#5 0x7ffff#19) := by
  decide

/-- `MOVZ X0, #0`, which the assembler writes `MOV X0, #0` (`strlen`). -/
theorem decode_d2800000 :
    decode 0xd2800000#32 = some (.moveWide .w64 .movz 0#5 0#16 0#2) := by
  decide

/-! ## Non-zero shifts -/

/-- `ADD X0, X1, X2, LSL #3`. -/
theorem decode_8b020c20 :
    decode 0x8b020c20#32 = some (.addSubShifted .w64 .add false 0#5 1#5 2#5 .lsl 3#6) := by
  decide

/-- `SUBS W3, W4, W5, ASR #31` (the largest 32-bit amount). -/
theorem decode_6b857c83 :
    decode 0x6b857c83#32 = some (.addSubShifted .w32 .sub true 3#5 4#5 5#5 .asr 31#6) := by
  decide

/-- `ADDS X6, X7, X8, LSR #63`. -/
theorem decode_ab48fce6 :
    decode 0xab48fce6#32 = some (.addSubShifted .w64 .add true 6#5 7#5 8#5 .lsr 63#6) := by
  decide

/-- `ADD X0, X0, X0, LSL #32` (allowed at 64 bits). -/
theorem decode_8b008000 :
    decode 0x8b008000#32 = some (.addSubShifted .w64 .add false 0#5 0#5 0#5 .lsl 32#6) := by
  decide

/-! ## Conditional branches -/

/-- `B.EQ` to the address 4 bytes before the instruction: `imm19 = 0x7FFFF`, which is `-1`
as a signed 19-bit number, and `4 * -1 = -4`. -/
theorem decode_54ffffe0 : decode 0x54ffffe0#32 = some (.bCond 0b0000#4 0x7ffff#19) := by
  decide

/-- `B.LE` to the address `0x48` bytes before the instruction: `imm19 = 0x7FFEE`, which is
`-18` as a signed 19-bit number, and `4 * -18 = -72 = -0x48`. -/
theorem decode_54fffdcd : decode 0x54fffdcd#32 = some (.bCond 0b1101#4 0x7ffee#19) := by
  decide

/-- `B.EQ` to the instruction itself: `imm19 = 0`. -/
theorem decode_54000000 : decode 0x54000000#32 = some (.bCond 0b0000#4 0#19) := by decide

/-- `B.AL` to the next instruction: `cond = 1110` and `imm19 = 1`. -/
theorem decode_5400002e : decode 0x5400002e#32 = some (.bCond 0b1110#4 1#19) := by decide

/-! ## ORR (shifted register) -/

/-- `ORR X3, X1, X2`. -/
theorem decode_aa020023 :
    decode 0xaa020023#32 = some (.logicalShifted .w64 .orr 3#5 1#5 2#5 .lsl 0#6) := by
  decide

/-- `ORR W3, W1, W2`. -/
theorem decode_2a020023 :
    decode 0x2a020023#32 = some (.logicalShifted .w32 .orr 3#5 1#5 2#5 .lsl 0#6) := by
  decide

/-- `ORR X0, X1, X2, LSL #4`. -/
theorem decode_aa021020 :
    decode 0xaa021020#32 = some (.logicalShifted .w64 .orr 0#5 1#5 2#5 .lsl 4#6) := by
  decide

/-- `ORR X0, X1, X2, ROR #3`: `shift = 11` is ROR here, where add/subtract has
UNDEFINED. -/
theorem decode_aac20c20 :
    decode 0xaac20c20#32 = some (.logicalShifted .w64 .orr 0#5 1#5 2#5 .ror 3#6) := by
  decide

/-- `ORR W0, W1, W2, LSR #31` (the largest 32-bit amount). -/
theorem decode_2a427c20 :
    decode 0x2a427c20#32 = some (.logicalShifted .w32 .orr 0#5 1#5 2#5 .lsr 31#6) := by
  decide

/-- `ORR W0, W1, W2, ASR #4`. -/
theorem decode_2a821020 :
    decode 0x2a821020#32 = some (.logicalShifted .w32 .orr 0#5 1#5 2#5 .asr 4#6) := by
  decide

/-- `ORR WZR, W1, W2`: register 31 as the destination. -/
theorem decode_2a02003f :
    decode 0x2a02003f#32 = some (.logicalShifted .w32 .orr 31#5 1#5 2#5 .lsl 0#6) := by
  decide

/-! ## LDRB (immediate) -/

/-- `LDRB W2, [X1], #1`: post-index, `imm9 = 1`. It differs from the pre-index word
`38401c22` in bit 11 alone. -/
theorem decode_38401422 :
    decode 0x38401422#32 = some (.loadStoreImm .ldrb 2#5 1#5 (.postIndex 1#9)) := by
  decide

/-- `LDRB W2, [X1, #-1]!`: pre-index with `imm9 = 0x1FF`, which is `-1` as a signed 9-bit
number. -/
theorem decode_385ffc22 :
    decode 0x385ffc22#32 = some (.loadStoreImm .ldrb 2#5 1#5 (.preIndex 0x1ff#9)) := by
  decide

/-- `LDRB W3, [X1], #-256`: post-index with `imm9 = 0x100`, the sign bit alone, the smallest
offset. -/
theorem decode_38500423 :
    decode 0x38500423#32 = some (.loadStoreImm .ldrb 3#5 1#5 (.postIndex 0x100#9)) := by
  decide

/-- `LDRB W3, [X1], #255`: post-index with `imm9 = 0x0FF`, the largest offset. -/
theorem decode_384ff423 :
    decode 0x384ff423#32 = some (.loadStoreImm .ldrb 3#5 1#5 (.postIndex 0x0ff#9)) := by
  decide

/-- `LDRB W3, [X4], #-1`: post-index with `imm9 = 0x1FF`. -/
theorem decode_385ff483 :
    decode 0x385ff483#32 = some (.loadStoreImm .ldrb 3#5 4#5 (.postIndex 0x1ff#9)) := by
  decide

/-- `LDRB W0, [X1, #2048]`: unsigned offset with `imm12 = 0x800`, the top bit alone. The
field is not signed. -/
theorem decode_39600020 :
    decode 0x39600020#32 = some (.loadStoreImm .ldrb 0#5 1#5 (.unsignedOffset 0x800#12)) := by
  decide

/-- `LDRB W0, [X1, #4095]`: unsigned offset with `imm12 = 0xFFF`, the largest offset. -/
theorem decode_397ffc20 :
    decode 0x397ffc20#32 = some (.loadStoreImm .ldrb 0#5 1#5 (.unsignedOffset 0xfff#12)) := by
  decide

/-- `LDRB W0, [SP]`: the base register field is 31, which for the base of a load is the
stack pointer. -/
theorem decode_394003e0 :
    decode 0x394003e0#32 = some (.loadStoreImm .ldrb 0#5 31#5 (.unsignedOffset 0#12)) := by
  decide

/-- `LDRB W0, [SP, #5]`. -/
theorem decode_394017e0 :
    decode 0x394017e0#32 = some (.loadStoreImm .ldrb 0#5 31#5 (.unsignedOffset 5#12)) := by
  decide

/-- `LDRB W0, [SP, #2048]`. -/
theorem decode_396003e0 :
    decode 0x396003e0#32 = some (.loadStoreImm .ldrb 0#5 31#5 (.unsignedOffset 0x800#12)) := by
  decide

/-- `LDRB W0, [SP, #16]!`: pre-index with the stack pointer as the base, `imm9 = 0x010`. -/
theorem decode_38410fe0 :
    decode 0x38410fe0#32 = some (.loadStoreImm .ldrb 0#5 31#5 (.preIndex 0x010#9)) := by
  decide

/-- `LDRB W0, [SP], #1`: post-index with the stack pointer as the base. -/
theorem decode_384017e0 :
    decode 0x384017e0#32 = some (.loadStoreImm .ldrb 0#5 31#5 (.postIndex 1#9)) := by
  decide

/-- `LDRB WZR, [SP], #1`: `Rn = Rt = 31` with writeback. This is not the CONSTRAINED
UNPREDICTABLE case (`n != 31` fails, `ldrb_imm.xml:290`), so the word decodes: the target is
the zero register and the base is the stack pointer. -/
theorem decode_384017ff :
    decode 0x384017ff#32 = some (.loadStoreImm .ldrb 31#5 31#5 (.postIndex 1#9)) := by
  decide

/-- `LDRB WZR, [SP, #1]!`: the same with pre-index. -/
theorem decode_38401fff :
    decode 0x38401fff#32 = some (.loadStoreImm .ldrb 31#5 31#5 (.preIndex 1#9)) := by
  decide

/-- `LDRB WZR, [X0]`: register 31 as the target is the zero register. -/
theorem decode_3940001f :
    decode 0x3940001f#32 = some (.loadStoreImm .ldrb 31#5 0#5 (.unsignedOffset 0#12)) := by
  decide

/-- `LDRB W1, [X1]`: `Rn = Rt` without writeback is defined, and decodes. -/
theorem decode_39400021 :
    decode 0x39400021#32 = some (.loadStoreImm .ldrb 1#5 1#5 (.unsignedOffset 0#12)) := by
  decide

/-- `LDRB W5, [X7, #3]`: three different values in the three fields. -/
theorem decode_39400ce5 :
    decode 0x39400ce5#32 = some (.loadStoreImm .ldrb 5#5 7#5 (.unsignedOffset 3#12)) := by
  decide

/-! ## CBZ and CBNZ -/

/-- `CBZ X3` to the instruction itself: 64-bit, `imm19 = 0`. -/
theorem decode_b4000003 :
    decode 0xb4000003#32 = some (.compareBranch .w64 .cbz 3#5 0#19) := by
  decide

/-- `CBZ X1` to the instruction itself. -/
theorem decode_b4000001 :
    decode 0xb4000001#32 = some (.compareBranch .w64 .cbz 1#5 0#19) := by
  decide

/-- `CBNZ X30` to the address 16 bytes after the instruction: `imm19 = 4`. -/
theorem decode_b500009e :
    decode 0xb500009e#32 = some (.compareBranch .w64 .cbnz 30#5 4#19) := by
  decide

/-- `CBNZ X3` to the address 8 bytes after the instruction: `imm19 = 2`. -/
theorem decode_b5000043 :
    decode 0xb5000043#32 = some (.compareBranch .w64 .cbnz 3#5 2#19) := by
  decide

/-- `CBZ WZR` to the address 12 bytes after the instruction: the register field is 31, the
zero register, and `imm19 = 3`. -/
theorem decode_3400007f :
    decode 0x3400007f#32 = some (.compareBranch .w32 .cbz 31#5 3#19) := by
  decide

/-- `CBNZ XZR` to the address 12 bytes before the instruction: `imm19 = 0x7FFFD`, which is
`-3` as a signed 19-bit number. -/
theorem decode_b5ffffbf :
    decode 0xb5ffffbf#32 = some (.compareBranch .w64 .cbnz 31#5 0x7fffd#19) := by
  decide

/-- `CBNZ XZR` to the address 4 bytes before the instruction: all bits of the word but bits
30, 27 and 25 are set. -/
theorem decode_b5ffffff :
    decode 0xb5ffffff#32 = some (.compareBranch .w64 .cbnz 31#5 0x7ffff#19) := by
  decide

/-- `CBZ W1` to the next instruction: `imm19 = 1`. -/
theorem decode_34000021 :
    decode 0x34000021#32 = some (.compareBranch .w32 .cbz 1#5 1#19) := by
  decide

/-- `CBZ W1` to the instruction itself. -/
theorem decode_34000001 :
    decode 0x34000001#32 = some (.compareBranch .w32 .cbz 1#5 0#19) := by
  decide

/-- `CBNZ W1` to the instruction itself. It differs from the CBZ word `34000001` in bit 24
alone, the `op` bit. -/
theorem decode_35000001 :
    decode 0x35000001#32 = some (.compareBranch .w32 .cbnz 1#5 0#19) := by
  decide

/-- `CBNZ W2` to the address 20 bytes before the instruction: `imm19 = 0x7FFFB`, which is
`-5` as a signed 19-bit number. -/
theorem decode_35ffff62 :
    decode 0x35ffff62#32 = some (.compareBranch .w32 .cbnz 2#5 0x7fffb#19) := by
  decide

/-- `CBZ WZR` to the address `0x400` bytes after the instruction: `imm19 = 0x100`, and
`4 * 0x100 = 0x400`. -/
theorem decode_3400201f :
    decode 0x3400201f#32 = some (.compareBranch .w32 .cbz 31#5 0x100#19) := by
  decide

/-- `CBZ XZR` to the address `0x100000` bytes before the instruction, the largest backward
branch: `imm19 = 0x40000`, the sign bit alone, which is `-2^18`. -/
theorem decode_b480001f :
    decode 0xb480001f#32 = some (.compareBranch .w64 .cbz 31#5 0x40000#19) := by
  decide

/-- `CBNZ X30` to the address `0xffffc` bytes after the instruction, the largest forward
branch: `imm19 = 0x3FFFF`, which is `2^18 - 1`. -/
theorem decode_b57ffffe :
    decode 0xb57ffffe#32 = some (.compareBranch .w64 .cbnz 30#5 0x3ffff#19) := by
  decide

/-- `CBZ XZR` to the address 4 bytes before the instruction: `imm19 = 0x7FFFF`. It differs
from the CBNZ word `b5ffffff` in bit 24 alone. -/
theorem decode_b4ffffff :
    decode 0xb4ffffff#32 = some (.compareBranch .w64 .cbz 31#5 0x7ffff#19) := by
  decide

/-! ## MOVZ -/

/-- `MOVZ W1, #0x1234`: 32-bit, `hw = 0`. -/
theorem decode_52824681 :
    decode 0x52824681#32 = some (.moveWide .w32 .movz 1#5 0x1234#16 0#2) := by
  decide

/-- `MOVZ W1, #0x1234, LSL #16`: 32-bit, `hw = 1`, the largest shift at 32 bits. -/
theorem decode_52a24681 :
    decode 0x52a24681#32 = some (.moveWide .w32 .movz 1#5 0x1234#16 1#2) := by
  decide

/-- `MOVZ X1, #0x1234, LSL #48`: 64-bit, `hw = 3`. -/
theorem decode_d2e24681 :
    decode 0xd2e24681#32 = some (.moveWide .w64 .movz 1#5 0x1234#16 3#2) := by
  decide

/-- `MOVZ W1, #0x8001`: an immediate with its top bit set. -/
theorem decode_52900021 :
    decode 0x52900021#32 = some (.moveWide .w32 .movz 1#5 0x8001#16 0#2) := by
  decide

/-- `MOVZ W1, #0x8001, LSL #16`. -/
theorem decode_52b00021 :
    decode 0x52b00021#32 = some (.moveWide .w32 .movz 1#5 0x8001#16 1#2) := by
  decide

/-- `MOVZ X1, #0x8001`. -/
theorem decode_d2900021 :
    decode 0xd2900021#32 = some (.moveWide .w64 .movz 1#5 0x8001#16 0#2) := by
  decide

/-- `MOVZ X1, #0x8001, LSL #32`: `hw = 2`, which is allowed at 64 bits. -/
theorem decode_d2d00021 :
    decode 0xd2d00021#32 = some (.moveWide .w64 .movz 1#5 0x8001#16 2#2) := by
  decide

/-- `MOVZ X1, #0x8001, LSL #48`. -/
theorem decode_d2f00021 :
    decode 0xd2f00021#32 = some (.moveWide .w64 .movz 1#5 0x8001#16 3#2) := by
  decide

/-- `MOVZ X2, #0x1, LSL #32`. -/
theorem decode_d2c00022 :
    decode 0xd2c00022#32 = some (.moveWide .w64 .movz 2#5 1#16 2#2) := by
  decide

/-- `MOVZ X2, #0xFFFF, LSL #48`: the largest immediate at the largest shift. -/
theorem decode_d2ffffe2 :
    decode 0xd2ffffe2#32 = some (.moveWide .w64 .movz 2#5 0xffff#16 3#2) := by
  decide

/-- `MOVZ XZR, #0x5`: register 31 as the destination. -/
theorem decode_d28000bf :
    decode 0xd28000bf#32 = some (.moveWide .w64 .movz 31#5 5#16 0#2) := by
  decide

/-- `MOVZ WZR, #0xFFFF, LSL #16`. -/
theorem decode_52bfffff :
    decode 0x52bfffff#32 = some (.moveWide .w32 .movz 31#5 0xffff#16 1#2) := by
  decide

/-- `MOVZ X0, #0xBEEF`. -/
theorem decode_d297dde0 :
    decode 0xd297dde0#32 = some (.moveWide .w64 .movz 0#5 0xbeef#16 0#2) := by
  decide

/-- `MOVZ X1, #0x8001, LSL #16`: 64-bit, `hw = 1`. It differs from the 32-bit word
`52b00021` in bit 31 alone, the `sf` bit. -/
theorem decode_d2b00021 :
    decode 0xd2b00021#32 = some (.moveWide .w64 .movz 1#5 0x8001#16 1#2) := by
  decide

/-! ## NOP -/

/-- `NOP`, the one hint word the model decodes. -/
theorem decode_d503201f : decode 0xd503201f#32 = some .nop := by decide

/-! ## BRK -/

/-- `BRK #1000`: `imm16 = 1000`, in bits 20:5 of the word (`0xD4200000 | 1000 << 5`). -/
theorem decode_d4207d00 : decode 0xd4207d00#32 = some (.brk 1000#16) := by decide

/-- `BRK #0`: the smallest immediate. The word is the fixed bits of BRK alone. -/
theorem decode_d4200000 : decode 0xd4200000#32 = some (.brk 0#16) := by decide

/-- `BRK #0xffff`: the largest immediate, all sixteen bits set. -/
theorem decode_d43fffe0 : decode 0xd43fffe0#32 = some (.brk 0xffff#16) := by decide

/-! ## ADD (immediate) -/

/-- `ADD X0, SP, #16`: the source register field is 31, which for ADD (immediate) is the
stack pointer. -/
theorem decode_910043e0 :
    decode 0x910043e0#32 = some (.addSubImm .w64 .add 0#5 31#5 16#12 false) := by
  decide

/-- `ADD X0, X0, #1`. -/
theorem decode_91000400 :
    decode 0x91000400#32 = some (.addSubImm .w64 .add 0#5 0#5 1#12 false) := by
  decide

/-- `MOV X29, SP`, that is `ADD X29, SP, #0`: the alias MOV (to/from SP)
(`add_addsub_imm.xml:30`; Arm ARM C6.2.278, p. C6-2441) decodes to the ADD it stands
for. -/
theorem decode_910003fd :
    decode 0x910003fd#32 = some (.addSubImm .w64 .add 29#5 31#5 0#12 false) := by
  decide

/-- `ADD SP, SP, #16`: register 31 in both fields, the stack pointer in both. -/
theorem decode_910043ff :
    decode 0x910043ff#32 = some (.addSubImm .w64 .add 31#5 31#5 16#12 false) := by
  decide

/-- `ADD W0, W1, #1`: 32-bit (`sf = 0`). -/
theorem decode_11000420 :
    decode 0x11000420#32 = some (.addSubImm .w32 .add 0#5 1#5 1#12 false) := by
  decide

/-- `ADD X0, X0, #1, LSL #12`: `sh = 1`. `imm12` is still 1; the shift is kept apart, as
`shift12`. It differs from the word `91000400` in bit 22 alone. -/
theorem decode_91400400 :
    decode 0x91400400#32 = some (.addSubImm .w64 .add 0#5 0#5 1#12 true) := by
  decide

/-- `ADD WSP, WSP, #1`: 32-bit with register 31 in both fields. -/
theorem decode_110007ff :
    decode 0x110007ff#32 = some (.addSubImm .w32 .add 31#5 31#5 1#12 false) := by
  decide

/-! ## LDR and STR (immediate) -/

/-- `LDR X1, [X0]`: 64-bit (`size = 11`), unsigned offset 0, base X0, target X1. -/
theorem decode_f9400001 :
    decode 0xf9400001#32 = some (.loadStoreImm (.ldr .w64) 1#5 0#5 (.unsignedOffset 0#12)) := by
  decide

/-- `LDR W1, [X0]`: 32-bit (`size = 10`). It differs from the word `f9400001` in bit 30
alone, the low bit of `size`. -/
theorem decode_b9400001 :
    decode 0xb9400001#32 = some (.loadStoreImm (.ldr .w32) 1#5 0#5 (.unsignedOffset 0#12)) := by
  decide

/-- `STR X1, [X0]`: 64-bit, `opc = 00`. It differs from the LDR word `f9400001` in bit 22
alone. -/
theorem decode_f9000001 :
    decode 0xf9000001#32 = some (.loadStoreImm (.str .w64) 1#5 0#5 (.unsignedOffset 0#12)) := by
  decide

/-- `STR W1, [X0]`: 32-bit. -/
theorem decode_b9000001 :
    decode 0xb9000001#32 = some (.loadStoreImm (.str .w32) 1#5 0#5 (.unsignedOffset 0#12)) := by
  decide

/-- `LDR XZR, [X0]`: register 31 as the target is the zero register. -/
theorem decode_f940001f :
    decode 0xf940001f#32 = some (.loadStoreImm (.ldr .w64) 31#5 0#5 (.unsignedOffset 0#12)) := by
  decide

/-- `STR XZR, [X0]`: register 31 as the register that is stored is the zero register. -/
theorem decode_f900001f :
    decode 0xf900001f#32 = some (.loadStoreImm (.str .w64) 31#5 0#5 (.unsignedOffset 0#12)) := by
  decide

/-- `STR X30, [SP, #-16]!`: pre-index with the stack pointer as the base, and
`imm9 = 0x1F0`, which is `-16` as a signed 9-bit number. `imm9` is in bytes: it is not
scaled. -/
theorem decode_f81f0ffe :
    decode 0xf81f0ffe#32 = some (.loadStoreImm (.str .w64) 30#5 31#5 (.preIndex 0x1f0#9)) := by
  decide

/-- `LDR X30, [SP], #16`: post-index with the stack pointer as the base, `imm9 = 16`. -/
theorem decode_f84107fe :
    decode 0xf84107fe#32 = some (.loadStoreImm (.ldr .w64) 30#5 31#5 (.postIndex 16#9)) := by
  decide

/-- `LDR X1, [X0], #8`: post-index, `imm9 = 8`. -/
theorem decode_f8408401 :
    decode 0xf8408401#32 = some (.loadStoreImm (.ldr .w64) 1#5 0#5 (.postIndex 8#9)) := by
  decide

/-- `LDR X1, [X0, #8]`: the unsigned offset of 8 bytes at 64 bits is `imm12 = 1`, the offset
divided by the size of the access (`ldr_imm_gen.xml:349`). The field is kept as it is. -/
theorem decode_f9400401 :
    decode 0xf9400401#32 = some (.loadStoreImm (.ldr .w64) 1#5 0#5 (.unsignedOffset 1#12)) := by
  decide

/-- `LDR W1, [X0, #8]`: the same offset of 8 bytes at 32 bits is `imm12 = 2`
(`ldr_imm_gen.xml:341`). -/
theorem decode_b9400801 :
    decode 0xb9400801#32 = some (.loadStoreImm (.ldr .w32) 1#5 0#5 (.unsignedOffset 2#12)) := by
  decide

/-- `STR X1, [SP, #8]`: the stack pointer as the base, `imm12 = 1`. -/
theorem decode_f90007e1 :
    decode 0xf90007e1#32 = some (.loadStoreImm (.str .w64) 1#5 31#5 (.unsignedOffset 1#12)) := by
  decide

/-- `STR W2, [X1, #4]!`: a 32-bit store with pre-index, `imm9 = 4`. -/
theorem decode_b8004c22 :
    decode 0xb8004c22#32 = some (.loadStoreImm (.str .w32) 2#5 1#5 (.preIndex 4#9)) := by
  decide

/-- `STR W2, [X1], #-4`: a 32-bit store with post-index and `imm9 = 0x1FC`, which is `-4`
as a signed 9-bit number. -/
theorem decode_b81fc422 :
    decode 0xb81fc422#32 = some (.loadStoreImm (.str .w32) 2#5 1#5 (.postIndex 0x1fc#9)) := by
  decide

/-- `LDR W2, [X1, #-4]!`: a 32-bit load with pre-index and `imm9 = 0x1FC`. -/
theorem decode_b85fcc22 :
    decode 0xb85fcc22#32 = some (.loadStoreImm (.ldr .w32) 2#5 1#5 (.preIndex 0x1fc#9)) := by
  decide

/-- The word `f84107fe` of `LDR X30, [SP], #16` with `Rt = 31`: `Rn = Rt = 31` with
writeback. This is not the CONSTRAINED UNPREDICTABLE case (`n != 31` fails,
`ldr_imm_gen.xml:365`), so the word decodes: a load into the zero register with the stack
pointer written back. -/
theorem decode_f84107ff :
    decode 0xf84107ff#32 = some (.loadStoreImm (.ldr .w64) 31#5 31#5 (.postIndex 16#9)) := by
  decide

/-- The word `f81f0ffe` of `STR X30, [SP, #-16]!` with `Rt = 31`: `Rn = Rt = 31` with
writeback, which is defined (`n != 31` fails, `str_imm_gen.xml:358`): a store of zeros with
the stack pointer written back. -/
theorem decode_f81f0fff :
    decode 0xf81f0fff#32 = some (.loadStoreImm (.str .w64) 31#5 31#5 (.preIndex 0x1f0#9)) := by
  decide

/-- `LDR X1, [X0, #16384]`: unsigned offset with `imm12 = 0x800`, the top bit alone, which
is 2048 accesses of eight bytes. The field is not signed. -/
theorem decode_f9600001 :
    decode 0xf9600001#32 =
      some (.loadStoreImm (.ldr .w64) 1#5 0#5 (.unsignedOffset 0x800#12)) := by
  decide

/-- `LDR X1, [X0, #8]!`: 64-bit, pre-index, `imm9 = 8`. It differs from the post-index word
`f8408401` in bit 11 alone. -/
theorem decode_f8408c01 :
    decode 0xf8408c01#32 = some (.loadStoreImm (.ldr .w64) 1#5 0#5 (.preIndex 8#9)) := by
  decide

/-! ## Words that give `none` -/

/-- Add/subtract class with `shift = 11`: UNDEFINED. -/
theorem decode_0bc00000 : decode 0x0bc00000#32 = none := by decide
/-- SUBS (64-bit) with `shift = 11`: UNDEFINED. -/
theorem decode_ebc10000 : decode 0xebc10000#32 = none := by decide
/-- ADD (32-bit) with `imm6 = 32` (`sf = 0`, `imm6[5] = 1`): UNDEFINED. -/
theorem decode_0b008000 : decode 0x0b008000#32 = none := by decide
/-- Bit 21 set: add/subtract (extended register), not modelled. -/
theorem decode_0b200000 : decode 0x0b200000#32 = none := by decide
/-- Conditional select with `S = 1`: UNALLOCATED. -/
theorem decode_7a9f3000 : decode 0x7a9f3000#32 = none := by decide
/-- `CSNEG W0, W0, WZR, CC`: not modelled. -/
theorem decode_5a9f3400 : decode 0x5a9f3400#32 = none := by decide
/-- `CSINC W0, W0, W2, LE`: not modelled. -/
theorem decode_1a82d400 : decode 0x1a82d400#32 = none := by decide
/-- Conditional select with `op2 = 10`: UNALLOCATED. -/
theorem decode_5a9f3800 : decode 0x5a9f3800#32 = none := by decide
/-- The RET form with `op4 = 00001`: UNALLOCATED. -/
theorem decode_d65f03c1 : decode 0xd65f03c1#32 = none := by decide
/-- `BR X30`: not modelled. -/
theorem decode_d61f03c0 : decode 0xd61f03c0#32 = none := by decide
/-- ORR (32-bit) with `imm6 = 32` (`sf = 0`, `imm6[5] = 1`): UNDEFINED. -/
theorem decode_2a028020 : decode 0x2a028020#32 = none := by decide
/-- `AND W0, W0, W1` (`opc = 00`, `N = 0`): not modelled. -/
theorem decode_0a010000 : decode 0x0a010000#32 = none := by decide
/-- `BIC W0, W0, W1` (`opc = 00`, `N = 1`): not modelled. -/
theorem decode_0a210000 : decode 0x0a210000#32 = none := by decide
/-- `MVN W0, W1`, that is `ORN W0, WZR, W1` (`opc = 01`, `N = 1`): not modelled. It differs
from the ORR word `2a0103e0` in bit 21 alone. -/
theorem decode_2a2103e0 : decode 0x2a2103e0#32 = none := by decide
/-- `EOR W0, W0, W1` (`opc = 10`, `N = 0`): not modelled. -/
theorem decode_4a010000 : decode 0x4a010000#32 = none := by decide
/-- `EON W0, W0, W1` (`opc = 10`, `N = 1`): not modelled. -/
theorem decode_4a210000 : decode 0x4a210000#32 = none := by decide
/-- `ANDS W0, W0, W1` (`opc = 11`, `N = 0`): not modelled. -/
theorem decode_6a010000 : decode 0x6a010000#32 = none := by decide
/-- `BICS W0, W0, W1` (`opc = 11`, `N = 1`): not modelled. -/
theorem decode_6a210000 : decode 0x6a210000#32 = none := by decide
/-- `BC.LT` (`o0 = 1`, FEAT_HBC), the word `5400008b` with bit 4 set: not modelled. -/
theorem decode_5400009b : decode 0x5400009b#32 = none := by decide
/-- `LDRB W1, [X1, #1]!`: pre-index with `Rn = Rt = 1`. CONSTRAINED UNPREDICTABLE
(`ldrb_imm.xml:290`; Arm ARM K1.2.17.11.1, p. K1-16824): the model gives `none`. It differs
from the word `38401c22` in the target register alone. -/
theorem decode_38401c21 : decode 0x38401c21#32 = none := by decide
/-- `LDRB W1, [X1], #1`: the same with post-index. -/
theorem decode_38401421 : decode 0x38401421#32 = none := by decide
/-- `LDURB W1, [X0, #1]` (unscaled immediate, `[11:10] = 00`): not modelled. -/
theorem decode_38401001 : decode 0x38401001#32 = none := by decide
/-- `LDTRB W1, [X0]` (unprivileged, `[11:10] = 10`): not modelled. -/
theorem decode_38400801 : decode 0x38400801#32 = none := by decide
/-- `STRB W1, [X0]` (`opc = 00`): not modelled. It differs from the LDRB word `39400001` in
bit 22 alone. -/
theorem decode_39000001 : decode 0x39000001#32 = none := by decide
/-- `STRB W1, [X0], #1` (post-index, `opc = 00`): not modelled. -/
theorem decode_38001401 : decode 0x38001401#32 = none := by decide
/-- `LDRSB W1, [X0]` (`opc = 11`): not modelled. -/
theorem decode_39c00001 : decode 0x39c00001#32 = none := by decide
/-- `LDRSB X1, [X0]` (`opc = 10`): not modelled. -/
theorem decode_39800001 : decode 0x39800001#32 = none := by decide
/-- `LDRSB W1, [X0, #1]!` (pre-index, `opc = 11`): not modelled. -/
theorem decode_38c01c01 : decode 0x38c01c01#32 = none := by decide
/-- `LDRH W1, [X0]` (`size = 01`): not modelled. -/
theorem decode_79400001 : decode 0x79400001#32 = none := by decide
/-- `LDR B1, [X0]` (`VR = 1`, SIMD&FP): not modelled. It differs from the LDRB word
`39400001` in bit 26 alone. -/
theorem decode_3d400001 : decode 0x3d400001#32 = none := by decide
/-- `TBZ W0, #0` to the address 4 bytes before the instruction: bits 30:25 are `011011`, the
class test and branch (immediate), not compare and branch. Not modelled. -/
theorem decode_3607ffe0 : decode 0x3607ffe0#32 = none := by decide
/-- `MOVN X0, #0x0` (move wide, `opc = 00`): not modelled. -/
theorem decode_92800000 : decode 0x92800000#32 = none := by decide
/-- `MOVK X0, #0x1` (move wide, `opc = 11`): not modelled. -/
theorem decode_f2800020 : decode 0xf2800020#32 = none := by decide
/-- Move wide at 32 bits with `hw = 10`, otherwise a MOVZ: UNDEFINED (`movz.xml:97`). -/
theorem decode_52c00000 : decode 0x52c00000#32 = none := by decide
/-- Move wide with `sf = 0` and `opc = 01`: UNALLOCATED. -/
theorem decode_32800000 : decode 0x32800000#32 = none := by decide
/-- Move wide with `sf = 1` and `opc = 01`: UNALLOCATED. -/
theorem decode_b2800000 : decode 0xb2800000#32 = none := by decide
/-- `HINT #0x1`, YIELD: the NOP word with `op2 = 001`. Not modelled. -/
theorem decode_d503203f : decode 0xd503203f#32 = none := by decide
/-- `HINT #0x7f`, a hint that is not allocated and so behaves as a NOP (`hint.xml:15-16`):
not modelled. `none` is not a claim that it is UNDEFINED. -/
theorem decode_d5032fff : decode 0xd5032fff#32 = none := by decide
/-- `HINT #0x20`, BTI: not modelled. -/
theorem decode_d503241f : decode 0xd503241f#32 = none := by decide
/-- `HINT #0x19`, PACIASP: not modelled. -/
theorem decode_d503233f : decode 0xd503233f#32 = none := by decide
/-- The NOP word with bits 4:0 changed from `11111` to `11110`, which the disassembler of
GNU Binutils 2.44 (`objdump`) prints as `msr s0_3_c2_c0_0, x30`: not a hint, and not
modelled. The test for NOP is on all 32 bits. -/
theorem decode_d503201e : decode 0xd503201e#32 = none := by decide
/-- `HINT #0x40` (`CRm = 1000`, `op2 = 000`), a hint that is not allocated: not modelled. It
differs from the NOP word in bit 11 alone. -/
theorem decode_d503281f : decode 0xd503281f#32 = none := by decide
/-- `LDRH W2, [X1, #1]!` (pre-index, `size = 01`): not modelled. It differs from the LDRB
word `38401c22` in bit 30 alone. -/
theorem decode_78401c22 : decode 0x78401c22#32 = none := by decide
/-- `LDR B2, [X1, #1]!` (pre-index, `VR = 1`, SIMD&FP): not modelled. It differs from the
LDRB word `38401c22` in bit 26 alone. -/
theorem decode_3c401c22 : decode 0x3c401c22#32 = none := by decide
/-- `STRB W2, [X1, #1]!` (pre-index, `opc = 00`): not modelled. It differs from the LDRB
word `38401c22` in bit 22 alone. -/
theorem decode_38001c22 : decode 0x38001c22#32 = none := by decide
/-- `LDRSB X2, [X1], #1` (post-index, `opc = 10`): not modelled. -/
theorem decode_38801422 : decode 0x38801422#32 = none := by decide
/-- The LDRB word `38401c22` with bit 21 set: unallocated, and not decoded. The test for
the pre-indexed class includes bit 21. -/
theorem decode_38601c22 : decode 0x38601c22#32 = none := by decide
/-- `LDRB W1, [X0, X1]` (register offset: bit 21 set and `10` in bits 11:10): another
class, not modelled. -/
theorem decode_38616801 : decode 0x38616801#32 = none := by decide
/-- `TBNZ W1, #0` to the instruction itself: bits 30:25 are `011011`, the class test and
branch (immediate). Not modelled. It differs from the CBNZ word `35000001` in bit 25
alone. -/
theorem decode_37000001 : decode 0x37000001#32 = none := by decide
/-- `SVC #0` (exception generation, `opc = 000`, `LL = 01`): not modelled. -/
theorem decode_d4000001 : decode 0xd4000001#32 = none := by decide
/-- `HLT #0` (exception generation, `opc = 010`): not modelled. -/
theorem decode_d4400000 : decode 0xd4400000#32 = none := by decide
/-- The word `d4200000` of `BRK #0` with `LL = 01`: unallocated, and not decoded. The test
for BRK includes the two bits of `LL`. -/
theorem decode_d4200001 : decode 0xd4200001#32 = none := by decide
/-- The word `d4200000` of `BRK #0` with `op2 = 001`: unallocated, and not decoded. The
test for BRK includes the three bits of `op2`. -/
theorem decode_d4200004 : decode 0xd4200004#32 = none := by decide
/-- `SUB SP, SP, #16` (add/subtract (immediate), `op = 1`, `S = 0`): not modelled. It
differs from the ADD word `910043ff` in bit 30 alone. -/
theorem decode_d10043ff : decode 0xd10043ff#32 = none := by decide
/-- `ADDS X0, X0, #1` (add/subtract (immediate), `op = 0`, `S = 1`): not modelled. It
differs from the ADD word `91000400` in bit 29 alone. -/
theorem decode_b1000400 : decode 0xb1000400#32 = none := by decide
/-- `CMP W0, #1`, that is `SUBS WZR, W0, #1` (add/subtract (immediate), `op = 1`, `S = 1`):
not modelled. -/
theorem decode_7100041f : decode 0x7100041f#32 = none := by decide
/-- The ADD word `91000400` with bit 23 set and `imm12 = 0`: bits 28:23 are `100011` and
bit 22 is clear, the class add/subtract (immediate, with tags), not add/subtract
(immediate). Not modelled. -/
theorem decode_91800000 : decode 0x91800000#32 = none := by decide
/-- `LDRSW X1, [X0]` (`size = 10`, `opc = 10`): not modelled. It differs from the LDR word
`b9400001` in bits 23:22, the field `opc`. -/
theorem decode_b9800001 : decode 0xb9800001#32 = none := by decide
/-- `PRFM PLDL1KEEP, [X0]` (`size = 11`, `opc = 10`): not modelled. -/
theorem decode_f9800000 : decode 0xf9800000#32 = none := by decide
/-- The LDR word `b9400001` with `opc = 11`: unallocated, and not decoded. -/
theorem decode_b9c00001 : decode 0xb9c00001#32 = none := by decide
/-- `LDR S1, [X0]` (`VR = 1`, SIMD&FP): not modelled. It differs from the LDR word
`b9400001` in bit 26 alone. -/
theorem decode_bd400001 : decode 0xbd400001#32 = none := by decide
/-- `STR D1, [X0]` (`VR = 1`, SIMD&FP): not modelled. It differs from the STR word
`f9000001` in bit 26 alone. -/
theorem decode_fd000001 : decode 0xfd000001#32 = none := by decide
/-- `LDUR X1, [X0, #1]` (unscaled immediate, `[11:10] = 00`): another class, not
modelled. -/
theorem decode_f8401001 : decode 0xf8401001#32 = none := by decide
/-- The word `f8408401` of `LDR X1, [X0], #8` with `Rt = 0`: post-index with
`Rn = Rt = 0`. CONSTRAINED UNPREDICTABLE (`ldr_imm_gen.xml:365`; Arm ARM K1.2.17.10.1,
p. K1-16824): the model gives `none`. -/
theorem decode_f8408400 : decode 0xf8408400#32 = none := by decide
/-- The word `b85fcc22` of `LDR W2, [X1, #-4]!` with `Rt = 1`: pre-index with
`Rn = Rt = 1`. CONSTRAINED UNPREDICTABLE, as the word before. -/
theorem decode_b85fcc21 : decode 0xb85fcc21#32 = none := by decide
/-- The word `b8004c22` of `STR W2, [X1, #4]!` with `Rt = 1`: a store with pre-index and
`Rn = Rt = 1`. CONSTRAINED UNPREDICTABLE (`str_imm_gen.xml:358`; Arm ARM K1.2.17.24.1,
p. K1-16829): the model gives `none`. -/
theorem decode_b8004c21 : decode 0xb8004c21#32 = none := by decide
/-- `LDR D1, [X0], #8` (post-index, `VR = 1`, SIMD&FP): not modelled. It differs from the
LDR word `f8408401` in bit 26 alone. -/
theorem decode_fc408401 : decode 0xfc408401#32 = none := by decide
/-- The word `f8408c01` of `LDR X1, [X0, #8]!` with bit 21 set. By the diagram of the
pre-indexed form (`ldr_imm_gen.xml:141-178`) its fields would be `size = 11`, `VR = 0`,
`opc = 01`, `imm9 = 8`, `[11:10] = 11`, `Rn = 0`, `Rt = 1`, but bit 21 is the fixed 0 of
that class, and here it is 1. With `111` in bits 29:27, `00` in bits 25:24, bit 21 set and
bit 10 set, the word is of the class load/store register (pac) (class `ldst_pac`,
`encodingindex.xml:87111-87222`), whose rows are LDRAA and LDRAB of FEAT_PAuth, which is
not in Armv8.0. The model gives `none`: the test for the pre-indexed class includes
bit 21. -/
theorem decode_f8608c01 : decode 0xf8608c01#32 = none := by decide

/-! ## Diagram form: every word of a class -/

open BitVec (extractLsb'_append_eq_of_le extractLsb'_append_eq_of_add_le getLsbD_extractLsb'
  getLsbD_append)

/-- Every add/subtract (shifted register) word with `shift = 11` gives `none` (UNDEFINED). -/
theorem decode_addSubShifted_shift_eq_three (sf op s : BitVec 1) (rm : Reg) (imm6 : BitVec 6)
    (rn rd : Reg) :
    decode (sf ++ op ++ s ++ 0b01011#5 ++ 0b11#2 ++ 0#1 ++ rm ++ imm6 ++ rn ++ rd) = none := by
  simp (disch := omega) only [decode, decodeDataProcReg, decodeAddSubShifted,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp

/-- Every 32-bit add/subtract (shifted register) word with `imm6[5] = 1` (an amount of 32
or more) gives `none` (UNDEFINED). -/
theorem decode_addSubShifted_w32_imm6_high (op s : BitVec 1) (shift : BitVec 2) (rm : Reg)
    (imm5 : BitVec 5) (rn rd : Reg) :
    decode (0#1 ++ op ++ s ++ 0b01011#5 ++ shift ++ 0#1 ++ rm ++ (1#1 ++ imm5) ++ rn ++ rd)
      = none := by
  simp (disch := omega) only [decode, decodeDataProcReg, decodeAddSubShifted, getLsbD_append,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le, getLsbD_extractLsb']
  simp

/-- Every 64-bit add/subtract (shifted register) word with `shift ≠ 11` decodes to its
fields. -/
theorem decode_addSubShifted_w64 (op s : BitVec 1) (shift : BitVec 2) (rm : Reg)
    (imm6 : BitVec 6) (rn rd : Reg) (hshift : shift ≠ 0b11#2) :
    decode (1#1 ++ op ++ s ++ 0b01011#5 ++ shift ++ 0#1 ++ rm ++ imm6 ++ rn ++ rd)
      = some (.addSubShifted .w64 (AddSubOp.ofOp op) (s == 1#1) rd rn rm (decodeShift shift)
          imm6) := by
  simp (disch := omega) only [decode, decodeDataProcReg, decodeAddSubShifted,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp [hshift, Width.ofSf]

/-- Every 32-bit add/subtract (shifted register) word with `shift ≠ 11` and `imm6[5] = 0`
(an amount below 32) decodes to its fields. -/
theorem decode_addSubShifted_w32 (op s : BitVec 1) (shift : BitVec 2) (rm : Reg)
    (imm5 : BitVec 5) (rn rd : Reg) (hshift : shift ≠ 0b11#2) :
    decode (0#1 ++ op ++ s ++ 0b01011#5 ++ shift ++ 0#1 ++ rm ++ (0#1 ++ imm5) ++ rn ++ rd)
      = some (.addSubShifted .w32 (AddSubOp.ofOp op) (s == 1#1) rd rn rm (decodeShift shift)
          (0#1 ++ imm5)) := by
  simp (disch := omega) only [decode, decodeDataProcReg, decodeAddSubShifted, getLsbD_append,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le, getLsbD_extractLsb']
  simp [hshift, Width.ofSf]

/-- Every 32-bit ORR (shifted register) word with `imm6[5] = 1` (an amount of 32 or more)
gives `none` (UNDEFINED). -/
theorem decode_orr_w32_imm6_high (shift : BitVec 2) (rm : Reg) (imm5 : BitVec 5)
    (rn rd : Reg) :
    decode (0#1 ++ 0b01#2 ++ 0b01010#5 ++ shift ++ 0#1 ++ rm ++ (1#1 ++ imm5) ++ rn ++ rd)
      = none := by
  simp (disch := omega) only [decode, decodeDataProcReg, decodeLogicalShifted, getLsbD_append,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le, getLsbD_extractLsb']
  simp

/-- Every 64-bit ORR (shifted register) word (`opc = 01`, `N = 0`) decodes to its fields,
with any of the four shifts. -/
theorem decode_orr_w64 (shift : BitVec 2) (rm : Reg) (imm6 : BitVec 6) (rn rd : Reg) :
    decode (1#1 ++ 0b01#2 ++ 0b01010#5 ++ shift ++ 0#1 ++ rm ++ imm6 ++ rn ++ rd)
      = some (.logicalShifted .w64 .orr rd rn rm (decodeShift shift) imm6) := by
  simp (disch := omega) only [decode, decodeDataProcReg, decodeLogicalShifted,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp [Width.ofSf]

/-- Every 32-bit ORR (shifted register) word (`opc = 01`, `N = 0`) with `imm6[5] = 0` (an
amount below 32) decodes to its fields, with any of the four shifts. -/
theorem decode_orr_w32 (shift : BitVec 2) (rm : Reg) (imm5 : BitVec 5) (rn rd : Reg) :
    decode (0#1 ++ 0b01#2 ++ 0b01010#5 ++ shift ++ 0#1 ++ rm ++ (0#1 ++ imm5) ++ rn ++ rd)
      = some (.logicalShifted .w32 .orr rd rn rm (decodeShift shift) (0#1 ++ imm5)) := by
  simp (disch := omega) only [decode, decodeDataProcReg, decodeLogicalShifted, getLsbD_append,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le, getLsbD_extractLsb']
  simp [Width.ofSf]

/-- Every word of the logical (shifted register) class that is not an ORR word gives
`none`: with `(opc, N)` other than `(01, 0)` it is AND, BIC, ORN, EOR, EON, ANDS or BICS,
which are not modelled, or the UNDEFINED case of one of them. -/
theorem decode_logicalShifted_not_orr (sf : BitVec 1) (opc shift : BitVec 2) (n : BitVec 1)
    (rm : Reg) (imm6 : BitVec 6) (rn rd : Reg) (notOrr : ¬ (opc = 0b01#2 ∧ n = 0#1)) :
    decode (sf ++ opc ++ 0b01010#5 ++ shift ++ n ++ rm ++ imm6 ++ rn ++ rd) = none := by
  simp (disch := omega) only [decode, decodeDataProcReg, decodeLogicalShifted,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp [notOrr]

/-- Every B.cond word (`o0 = 0`) decodes to its two fields. -/
theorem decode_bCond (imm19 : BitVec 19) (cond : BitVec 4) :
    decode (0b01010100#8 ++ imm19 ++ 0#1 ++ cond) = some (.bCond cond imm19) := by
  simp (disch := omega) only [decode, decodeBranchSys, decodeCondBranch,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp

/-- Every BC.cond word (`o0 = 1`, FEAT_HBC) gives `none`: not modelled. -/
theorem decode_bcCond_none (imm19 : BitVec 19) (cond : BitVec 4) :
    decode (0b01010100#8 ++ imm19 ++ 1#1 ++ cond) = none := by
  simp (disch := omega) only [decode, decodeBranchSys, decodeCondBranch,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp

/-- Every CSEL word (`op = 0`, `S = 0`, `op2 = 00`) decodes to its fields. -/
theorem decode_csel (sf : BitVec 1) (rm : Reg) (cond : BitVec 4) (rn rd : Reg) :
    decode (sf ++ 0#1 ++ 0#1 ++ 0b11010100#8 ++ rm ++ cond ++ 0b00#2 ++ rn ++ rd)
      = some (.condSelect (Width.ofSf sf) .csel rd rn rm cond) := by
  simp (disch := omega) only [decode, decodeDataProcReg, decodeCondSelect,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp

/-- Every CSINV word (`op = 1`, `S = 0`, `op2 = 00`) decodes to its fields. -/
theorem decode_csinv (sf : BitVec 1) (rm : Reg) (cond : BitVec 4) (rn rd : Reg) :
    decode (sf ++ 1#1 ++ 0#1 ++ 0b11010100#8 ++ rm ++ cond ++ 0b00#2 ++ rn ++ rd)
      = some (.condSelect (Width.ofSf sf) .csinv rd rn rm cond) := by
  simp (disch := omega) only [decode, decodeDataProcReg, decodeCondSelect,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp

/-- Every RET word (`opc = 0010`, `op2 = 11111`, `op3 = 000000`, `op4 = 00000`) decodes to
`.ret Rn`. -/
theorem decode_ret (rn : Reg) :
    decode (0b1101011#7 ++ 0b0010#4 ++ 0b11111#5 ++ 0#6 ++ rn ++ 0#5) = some (.ret rn) := by
  simp (disch := omega) only [decode, decodeBranchSys, decodeRet,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp

/-- Every word of the class compare and branch (immediate) decodes to its fields: `op = 0`
is CBZ and `op = 1` is CBNZ, at both data sizes. The class has no UNDEFINED case. -/
theorem decode_compareBranch (sf op : BitVec 1) (imm19 : BitVec 19) (rt : Reg) :
    decode (sf ++ 0b011010#6 ++ op ++ imm19 ++ rt) =
      some (.compareBranch (Width.ofSf sf) (CompareBranchOp.ofOp op) rt imm19) := by
  simp (disch := omega) only [decode, decodeBranchSys, decodeCompareBranch,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp

/-- Every 64-bit MOVZ word (`opc = 10`) decodes to its fields, with any `hw`. -/
theorem decode_movz_w64 (hw : BitVec 2) (imm16 : BitVec 16) (rd : Reg) :
    decode (1#1 ++ 0b10#2 ++ 0b100101#6 ++ hw ++ imm16 ++ rd) =
      some (.moveWide .w64 .movz rd imm16 hw) := by
  simp (disch := omega) only [decode, decodeDataProcImm, decodeMoveWide,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp [Width.ofSf]

/-- Every 32-bit MOVZ word (`opc = 10`) with `hw[1] = 0` (a shift of 0 or 16) decodes to
its fields. -/
theorem decode_movz_w32 (hw0 : BitVec 1) (imm16 : BitVec 16) (rd : Reg) :
    decode (0#1 ++ 0b10#2 ++ 0b100101#6 ++ (0#1 ++ hw0) ++ imm16 ++ rd) =
      some (.moveWide .w32 .movz rd imm16 (0#1 ++ hw0)) := by
  simp (disch := omega) only [decode, decodeDataProcImm, decodeMoveWide, getLsbD_append,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le, getLsbD_extractLsb']
  simp [Width.ofSf]

/-- Every 32-bit move wide word with `hw[1] = 1` (a shift of 32 or 48) gives `none`
(UNDEFINED, `movz.xml:97`), for every `opc`: MOVN, MOVZ, MOVK and the unallocated one. -/
theorem decode_moveWide_w32_hw_high (opc : BitVec 2) (hw0 : BitVec 1) (imm16 : BitVec 16)
    (rd : Reg) :
    decode (0#1 ++ opc ++ 0b100101#6 ++ (1#1 ++ hw0) ++ imm16 ++ rd) = none := by
  simp (disch := omega) only [decode, decodeDataProcImm, decodeMoveWide, getLsbD_append,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le, getLsbD_extractLsb']
  simp

/-- Every word of the move wide class that is not a MOVZ word gives `none`: with `opc`
other than `10` it is MOVN or MOVK, which are not modelled, or unallocated. -/
theorem decode_moveWide_not_movz (sf : BitVec 1) (opc hw : BitVec 2) (imm16 : BitVec 16)
    (rd : Reg) (notMovz : opc ≠ 0b10#2) :
    decode (sf ++ opc ++ 0b100101#6 ++ hw ++ imm16 ++ rd) = none := by
  simp (disch := omega) only [decode, decodeDataProcImm, decodeMoveWide,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp [notMovz]

/-- Every LDRB (immediate) word with an unsigned offset (`size = 00`, `VR = 0`,
`opc = 01`) decodes to its fields. There is no writeback, so `Rn = Rt` is allowed. -/
theorem decode_ldrb_unsigned (imm12 : BitVec 12) (rn rt : Reg) :
    decode (0b00#2 ++ 0b111#3 ++ 0#1 ++ 0b01#2 ++ 0b01#2 ++ imm12 ++ rn ++ rt) =
      some (.loadStoreImm .ldrb rt rn (.unsignedOffset imm12)) := by
  simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStoreUnsigned,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp [decodeLoadStoreOp]

/-- Every post-index LDRB (immediate) word decodes to its fields, unless `Rn = Rt` and
`Rn ≠ 31` (`ldrb_imm.xml:290`). -/
theorem decode_ldrb_post (imm9 : BitVec 9) (rn rt : Reg) (ok : ¬ (rn = rt ∧ rn ≠ 31#5)) :
    decode (0b00#2 ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b01#2 ++ 0#1 ++ imm9 ++ 0b01#2 ++ rn ++ rt) =
      some (.loadStoreImm .ldrb rt rn (.postIndex imm9)) := by
  simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStorePost,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp [decodeLoadStoreOp, ok]

/-- Every pre-index LDRB (immediate) word decodes to its fields, unless `Rn = Rt` and
`Rn ≠ 31` (`ldrb_imm.xml:290`). -/
theorem decode_ldrb_pre (imm9 : BitVec 9) (rn rt : Reg) (ok : ¬ (rn = rt ∧ rn ≠ 31#5)) :
    decode (0b00#2 ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b01#2 ++ 0#1 ++ imm9 ++ 0b11#2 ++ rn ++ rt) =
      some (.loadStoreImm .ldrb rt rn (.preIndex imm9)) := by
  simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStorePre,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp [decodeLoadStoreOp, ok]

/-- Every post-index LDRB (immediate) word whose base register is also its target, and
not register 31, gives `none`: CONSTRAINED UNPREDICTABLE (`ldrb_imm.xml:290`; Arm ARM
K1.2.17.11.1, p. K1-16824). -/
theorem decode_ldrb_post_overlap (imm9 : BitVec 9) (r : Reg) (h : r ≠ 31#5) :
    decode (0b00#2 ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b01#2 ++ 0#1 ++ imm9 ++ 0b01#2 ++ r ++ r)
      = none := by
  simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStorePost,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp [decodeLoadStoreOp, h]

/-- Every pre-index LDRB (immediate) word whose base register is also its target, and not
register 31, gives `none`: CONSTRAINED UNPREDICTABLE, as for the post-index form. -/
theorem decode_ldrb_pre_overlap (imm9 : BitVec 9) (r : Reg) (h : r ≠ 31#5) :
    decode (0b00#2 ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b01#2 ++ 0#1 ++ imm9 ++ 0b11#2 ++ r ++ r)
      = none := by
  simp (disch := omega) only [decode, decodeLoadStore, decodeLoadStorePre,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp [decodeLoadStoreOp, h]

/-- Every BRK word (`opc = 001`, `op2 = 000`, `LL = 00`; `brk.xml:33-65`) decodes to
`.brk imm16`, with `imm16` the bits 20:5 of the word. -/
theorem decode_brk (imm16 : BitVec 16) :
    decode (0b11010100#8 ++ 0b001#3 ++ imm16 ++ 0b000#3 ++ 0b00#2) = some (.brk imm16) := by
  simp (disch := omega) only [decode, decodeBranchSys, decodeExceptionGen,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp

/-- Every word of the class exception generation that is not a BRK word gives `none`: it is
SVC, HVC, SMC, HLT, DCPS1, DCPS2 or DCPS3, which are not modelled, or unallocated
(`encodingindex.xml:76589-76727`). With `decode_brk` this covers the whole class. -/
theorem decode_exceptionGen_not_brk (opc : BitVec 3) (imm16 : BitVec 16) (op2 : BitVec 3)
    (ll : BitVec 2) (notBrk : ¬ (opc = 0b001#3 ∧ op2 = 0b000#3 ∧ ll = 0b00#2)) :
    decode (0b11010100#8 ++ opc ++ imm16 ++ op2 ++ ll) = none := by
  simp (disch := omega) only [decode, decodeBranchSys, decodeExceptionGen,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp [notBrk]

/-- Every ADD (immediate) word (`op = 0`, `S = 0`; `add_addsub_imm.xml:48-78`) decodes to
its fields, at both data sizes and with both values of `sh`. The class has no UNDEFINED
case, and register 31 is allowed in both register fields. -/
theorem decode_addImm (sf sh : BitVec 1) (imm12 : BitVec 12) (rn rd : Reg) :
    decode (sf ++ 0#1 ++ 0#1 ++ 0b100010#6 ++ sh ++ imm12 ++ rn ++ rd) =
      some (.addSubImm (Width.ofSf sf) .add rd rn imm12 (sh == 1#1)) := by
  simp (disch := omega) only [decode, decodeDataProcImm, decodeAddSubImm,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp

/-- Every word of the class add/subtract (immediate) that is not an ADD word gives `none`:
with `(op, S)` other than `(0, 0)` it is ADDS, SUB or SUBS (immediate), which are not
modelled (`encodingindex.xml:75025-75134`). With `decode_addImm` this covers the whole
class. -/
theorem decode_addSubImm_not_add (sf op s sh : BitVec 1) (imm12 : BitVec 12) (rn rd : Reg)
    (notAdd : ¬ (op = 0#1 ∧ s = 0#1)) :
    decode (sf ++ op ++ s ++ 0b100010#6 ++ sh ++ imm12 ++ rn ++ rd) = none := by
  simp (disch := omega) only [decode, decodeDataProcImm, decodeAddSubImm,
    extractLsb'_append_eq_of_le, extractLsb'_append_eq_of_add_le]
  simp [notAdd]

/-- Every LDR (immediate) word with an unsigned offset (`size = 1x`, `VR = 0`,
`opc = 01`) decodes to its fields. `sz` is bit 30, the low bit of `size`: `0` is the
32-bit and `1` the 64-bit form; bit 31 is 1. There is no writeback, so `Rn = Rt` is
allowed. `imm12` is kept as it is in the word. -/
theorem decode_ldr_unsigned (sz : BitVec 1) (imm12 : BitVec 12) (rn rt : Reg) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b01#2 ++ 0b01#2 ++ imm12 ++ rn ++ rt) =
      some (.loadStoreImm (.ldr (Width.ofSf sz)) rt rn (.unsignedOffset imm12)) :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_ldr_unsigned sz imm12 rn rt

/-- Every post-index LDR (immediate) word decodes to its fields, at both data sizes,
unless `Rn = Rt` and `Rn ≠ 31` (`ldr_imm_gen.xml:365`). -/
theorem decode_ldr_post (sz : BitVec 1) (imm9 : BitVec 9) (rn rt : Reg)
    (ok : ¬ (rn = rt ∧ rn ≠ 31#5)) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b01#2 ++ 0#1 ++ imm9 ++ 0b01#2 ++ rn ++ rt)
      = some (.loadStoreImm (.ldr (Width.ofSf sz)) rt rn (.postIndex imm9)) :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_ldr_post sz imm9 rn rt ok

/-- Every pre-index LDR (immediate) word decodes to its fields, at both data sizes, unless
`Rn = Rt` and `Rn ≠ 31` (`ldr_imm_gen.xml:365`). -/
theorem decode_ldr_pre (sz : BitVec 1) (imm9 : BitVec 9) (rn rt : Reg)
    (ok : ¬ (rn = rt ∧ rn ≠ 31#5)) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b01#2 ++ 0#1 ++ imm9 ++ 0b11#2 ++ rn ++ rt)
      = some (.loadStoreImm (.ldr (Width.ofSf sz)) rt rn (.preIndex imm9)) :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_ldr_pre sz imm9 rn rt ok

/-- Every post-index LDR (immediate) word whose base register is also its `Rt`, and not
register 31, gives `none`: CONSTRAINED UNPREDICTABLE (`ldr_imm_gen.xml:365`; Arm ARM
K1.2.17.10.1, p. K1-16824). -/
theorem decode_ldr_post_overlap (sz : BitVec 1) (imm9 : BitVec 9) (r : Reg) (h : r ≠ 31#5) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b01#2 ++ 0#1 ++ imm9 ++ 0b01#2 ++ r ++ r)
      = none :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_ldr_post_overlap sz imm9 r h

/-- Every pre-index LDR (immediate) word whose base register is also its `Rt`, and not
register 31, gives `none`: CONSTRAINED UNPREDICTABLE, as for the post-index form. -/
theorem decode_ldr_pre_overlap (sz : BitVec 1) (imm9 : BitVec 9) (r : Reg) (h : r ≠ 31#5) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b01#2 ++ 0#1 ++ imm9 ++ 0b11#2 ++ r ++ r)
      = none :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_ldr_pre_overlap sz imm9 r h

/-- Every STR (immediate) word with an unsigned offset (`size = 1x`, `VR = 0`,
`opc = 00`) decodes to its fields. `sz` is bit 30, the low bit of `size`: `0` is the
32-bit and `1` the 64-bit form; bit 31 is 1. There is no writeback, so `Rn = Rt` is
allowed. `imm12` is kept as it is in the word. -/
theorem decode_str_unsigned (sz : BitVec 1) (imm12 : BitVec 12) (rn rt : Reg) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b01#2 ++ 0b00#2 ++ imm12 ++ rn ++ rt) =
      some (.loadStoreImm (.str (Width.ofSf sz)) rt rn (.unsignedOffset imm12)) :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_str_unsigned sz imm12 rn rt

/-- Every post-index STR (immediate) word decodes to its fields, at both data sizes,
unless `Rn = Rt` and `Rn ≠ 31` (`str_imm_gen.xml:358`). -/
theorem decode_str_post (sz : BitVec 1) (imm9 : BitVec 9) (rn rt : Reg)
    (ok : ¬ (rn = rt ∧ rn ≠ 31#5)) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b00#2 ++ 0#1 ++ imm9 ++ 0b01#2 ++ rn ++ rt)
      = some (.loadStoreImm (.str (Width.ofSf sz)) rt rn (.postIndex imm9)) :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_str_post sz imm9 rn rt ok

/-- Every pre-index STR (immediate) word decodes to its fields, at both data sizes, unless
`Rn = Rt` and `Rn ≠ 31` (`str_imm_gen.xml:358`). -/
theorem decode_str_pre (sz : BitVec 1) (imm9 : BitVec 9) (rn rt : Reg)
    (ok : ¬ (rn = rt ∧ rn ≠ 31#5)) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b00#2 ++ 0#1 ++ imm9 ++ 0b11#2 ++ rn ++ rt)
      = some (.loadStoreImm (.str (Width.ofSf sz)) rt rn (.preIndex imm9)) :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_str_pre sz imm9 rn rt ok

/-- Every post-index STR (immediate) word whose base register is also its `Rt`, and not
register 31, gives `none`: CONSTRAINED UNPREDICTABLE (`str_imm_gen.xml:358`; Arm ARM
K1.2.17.24.1, p. K1-16829). -/
theorem decode_str_post_overlap (sz : BitVec 1) (imm9 : BitVec 9) (r : Reg) (h : r ≠ 31#5) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b00#2 ++ 0#1 ++ imm9 ++ 0b01#2 ++ r ++ r)
      = none :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_str_post_overlap sz imm9 r h

/-- Every pre-index STR (immediate) word whose base register is also its `Rt`, and not
register 31, gives `none`: CONSTRAINED UNPREDICTABLE, as for the post-index form. -/
theorem decode_str_pre_overlap (sz : BitVec 1) (imm9 : BitVec 9) (r : Reg) (h : r ≠ 31#5) :
    decode (1#1 ++ sz ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ 0b00#2 ++ 0#1 ++ imm9 ++ 0b11#2 ++ r ++ r)
      = none :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_str_pre_overlap sz imm9 r h

/-! ## Families that give `none`

Every word of a family, in diagram form. In the load/store words the class bits 29:24 are
written as one group, `(0b111#3 ++ vr ++ 0b01#2)` or `(0b111#3 ++ vr ++ 0b00#2)`: they are
the bits `111[29:27] VR[26] 01[25:24]` of the class diagrams, in the same order. -/

/-- Every word of the class load/store register (unsigned immediate) whose
`(size, VR, opc)` is not a modelled row gives `none`. The modelled rows are `(00, 0, 01)`,
LDRB; `(10, 0, 01)` and `(11, 0, 01)`, LDR; `(10, 0, 00)` and `(11, 0, 00)`, STR. Every
other word is STRB, LDRSB, LDRH, STRH, LDRSH, LDRSW, PRFM, a SIMD&FP row or another row of
the class (`encodingindex.xml:87986-88216`), none of which is modelled. With
`decode_ldrb_unsigned`, `decode_ldr_unsigned` and `decode_str_unsigned` this covers the
whole class. -/
theorem decode_loadStoreUnsigned_not_modelled (size : BitVec 2) (vr : BitVec 1)
    (opc : BitVec 2) (imm12 : BitVec 12) (rn rt : Reg)
    (notModelled : ¬ (vr = 0#1 ∧ ((size = 0b00#2 ∧ opc = 0b01#2) ∨
      ((size = 0b10#2 ∨ size = 0b11#2) ∧ (opc = 0b01#2 ∨ opc = 0b00#2))))) :
    decode (size ++ (0b111#3 ++ vr ++ 0b01#2) ++ opc ++ imm12 ++ rn ++ rt) = none :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_loadStoreUnsigned_not_modelled size vr opc
    imm12 rn rt notModelled

/-- Every word of the class load/store register (immediate post-indexed) whose
`(size, VR, opc)` is not a modelled row (LDRB, LDR, STR, as in
`decode_loadStoreUnsigned_not_modelled`) gives `none` (`encodingindex.xml:86623-86866`).
With `decode_ldrb_post`, `decode_ldrb_post_overlap` and the same two theorems for LDR and
for STR this covers the whole class. -/
theorem decode_loadStorePost_not_modelled (size : BitVec 2) (vr : BitVec 1) (opc : BitVec 2)
    (imm9 : BitVec 9) (rn rt : Reg)
    (notModelled : ¬ (vr = 0#1 ∧ ((size = 0b00#2 ∧ opc = 0b01#2) ∨
      ((size = 0b10#2 ∨ size = 0b11#2) ∧ (opc = 0b01#2 ∨ opc = 0b00#2))))) :
    decode (size ++ (0b111#3 ++ vr ++ 0b00#2) ++ opc ++ 0#1 ++ imm9 ++ 0b01#2 ++ rn ++ rt)
      = none :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_loadStorePost_not_modelled size vr opc imm9
    rn rt notModelled

/-- Every word of the class load/store register (immediate pre-indexed) whose
`(size, VR, opc)` is not a modelled row (LDRB, LDR, STR) gives `none`
(`encodingindex.xml:86867-87110`). With `decode_ldrb_pre`, `decode_ldrb_pre_overlap` and
the same two theorems for LDR and for STR this covers the whole class. -/
theorem decode_loadStorePre_not_modelled (size : BitVec 2) (vr : BitVec 1) (opc : BitVec 2)
    (imm9 : BitVec 9) (rn rt : Reg)
    (notModelled : ¬ (vr = 0#1 ∧ ((size = 0b00#2 ∧ opc = 0b01#2) ∨
      ((size = 0b10#2 ∨ size = 0b11#2) ∧ (opc = 0b01#2 ∨ opc = 0b00#2))))) :
    decode (size ++ (0b111#3 ++ vr ++ 0b00#2) ++ opc ++ 0#1 ++ imm9 ++ 0b11#2 ++ rn ++ rt)
      = none :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_loadStorePre_not_modelled size vr opc imm9 rn
    rt notModelled

/-- Every word with `111` in bits 29:27, `00` in bits 25:24 and bit 21 set gives `none`,
whatever bits 11:10 are: the register-offset loads and stores and their neighbours, which
are other classes (Arm ARM C4.1, p. C4-878). The tests for the post-indexed and the
pre-indexed class include bit 21. -/
theorem decode_loadStore_bit21_none (size : BitVec 2) (vr : BitVec 1) (opc : BitVec 2)
    (imm9 : BitVec 9) (op2 : BitVec 2) (rn rt : Reg) :
    decode (size ++ (0b111#3 ++ vr ++ 0b00#2) ++ opc ++ 1#1 ++ imm9 ++ op2 ++ rn ++ rt)
      = none :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_loadStore_bit21_none size vr opc imm9 op2 rn rt

/-- Every word with `111` in bits 29:27, `00` in bits 25:24 and `00` in bits 11:10 gives
`none`, whatever bit 21 is: with bit 21 clear it is in the class load/store register
(unscaled immediate), LDURB among them (Arm ARM C4.1, p. C4-878). -/
theorem decode_loadStore_unscaled_none (size : BitVec 2) (vr : BitVec 1) (opc : BitVec 2)
    (b21 : BitVec 1) (imm9 : BitVec 9) (rn rt : Reg) :
    decode (size ++ (0b111#3 ++ vr ++ 0b00#2) ++ opc ++ b21 ++ imm9 ++ 0b00#2 ++ rn ++ rt)
      = none :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_loadStore_unscaled_none size vr opc b21 imm9
    rn rt

/-- Every word with `111` in bits 29:27, `00` in bits 25:24 and `10` in bits 11:10 gives
`none`, whatever bit 21 is: with bit 21 clear it is in the class load/store register
(unprivileged), LDTRB among them, and with bit 21 set in the class load/store register
(register offset) (Arm ARM C4.1, p. C4-878). -/
theorem decode_loadStore_unprivileged_none (size : BitVec 2) (vr : BitVec 1)
    (opc : BitVec 2) (b21 : BitVec 1) (imm9 : BitVec 9) (rn rt : Reg) :
    decode (size ++ (0b111#3 ++ vr ++ 0b00#2) ++ opc ++ b21 ++ imm9 ++ 0b10#2 ++ rn ++ rt)
      = none :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_loadStore_unprivileged_none size vr opc b21
    imm9 rn rt

/-- Every word with `011011` in bits 30:25 gives `none`: the class test and branch
(immediate), TBZ and TBNZ, whose diagram is `b5[31] 011011[30:25] op[24] b40[23:19]
imm14[18:5] Rt[4:0]` (class `testbranch`, `encodingindex.xml:77527-77578`; Arm ARM C4.1,
p. C4-819). Its fixed bits differ from those of the class compare and branch in bit 25
alone. It is not modelled. -/
theorem decode_testBranch_none (b5 op : BitVec 1) (b40 : BitVec 5) (imm14 : BitVec 14)
    (rt : Reg) : decode (b5 ++ 0b011011#6 ++ op ++ b40 ++ imm14 ++ rt) = none :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_testBranch_none b5 op b40 imm14 rt

/-- Every word of the hint class other than the NOP word gives `none`. The class diagram
is `110[31:29] 101[28:26] 01000000110010[25:12] CRm[11:8] op2[7:5] 11111[4:0]` (class
`hints`, `encodingindex.xml:76787-77016`). NOP is `CRm = 0000` and `op2 = 000`. The other
127 words are other hint instructions, or are not allocated and "behave as NOPs"
(`hint.xml:15-16`); the model decodes none of them. -/
theorem decode_hint_not_nop (crm : BitVec 4) (op2 : BitVec 3)
    (notNop : ¬ (crm = 0b0000#4 ∧ op2 = 0b000#3)) :
    decode (0b110#3 ++ 0b101#3 ++ 0b01000000110010#14 ++ crm ++ op2 ++ 0b11111#5) = none :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_hint_not_nop crm op2 notNop

/-- `decode` gives NOP for the word `d503201f` and for no other word: the test for NOP is
on all 32 bits. So no other word of the hint class, and no word of another class, is taken
for a NOP. -/
theorem decode_eq_nop_iff {word : BitVec 32} :
    decode word = some .nop ↔ word = 0xd503201f#32 :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_eq_nop_iff

/-- `decode` gives `BRK #imm16` for the word `11010100001[31:21] imm16[20:5] 00000[4:0]`,
that is `0xD4200000 | imm16 << 5` (`brk.xml:33-65`), and for no other word. So a word that
decodes to a BRK holds the immediate of the instruction in its bits 20:5, and no word of
another class, and no other row of the exception generation class, is taken for a BRK. -/
theorem decode_eq_brk_iff (word : BitVec 32) (imm16 : BitVec 16) :
    decode word = some (.brk imm16) ↔ word = 0b11010100001#11 ++ imm16 ++ 0b00000#5 :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_eq_brk_iff word imm16

/-! ## Well-formed results -/

/-- `decode` never produces an add/subtract instruction with the ROR shift, nor a 32-bit
one with an amount of 32 or more (the two UNDEFINED cases of the Decode section). -/
theorem decode_addSubShifted_wellFormed {word : BitVec 32} {w : Width} {op : AddSubOp}
    {setFlags : Bool} {rd rn rm : Reg} {shift : ShiftType} {amount : BitVec 6}
    (h : decode word = some (.addSubShifted w op setFlags rd rn rm shift amount)) :
    shift ≠ .ror ∧ (w = .w32 → amount.toNat < 32) :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_addSubShifted_wellFormed h

/-- `decode` never produces a 32-bit logical (shifted register) instruction with an amount
of 32 or more (the UNDEFINED case of the Decode section, `orr_log_shift.xml:115`). Nothing
is said about the shift: all four are allowed here, ROR too (`decode_aac20c20`). -/
theorem decode_logicalShifted_wellFormed {word : BitVec 32} {w : Width}
    {op : LogicalShiftedOp} {rd rn rm : Reg} {shift : ShiftType} {amount : BitVec 6}
    (h : decode word = some (.logicalShifted w op rd rn rm shift amount)) :
    w = .w32 → amount.toNat < 32 :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_logicalShifted_wellFormed h

/-- `decode` never produces a 32-bit MOVZ with `hw` of 2 or more, that is, with a shift of
32 or 48 (the UNDEFINED case of the Decode section, `movz.xml:97`). So for a decoded MOVZ
the 16 bits of the immediate lie inside the data size: `pos + 15 < datasize`. -/
theorem decode_moveWide_wellFormed {word : BitVec 32} {w : Width} {op : MoveWideOp}
    {rd : Reg} {imm16 : BitVec 16} {hw : BitVec 2}
    (h : decode word = some (.moveWide w op rd imm16 hw)) : w = .w32 → hw.toNat < 2 :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_moveWide_wellFormed h

/-- `decode` never produces an LDRB, LDR or STR with writeback (pre-index or post-index)
whose base register is also its `Rt`, unless that register is 31: the CONSTRAINED
UNPREDICTABLE case of the shared Decode sections, `wback && n == t && n != 31`
(`ldrb_imm.xml:290`, `ldr_imm_gen.xml:365`, `str_imm_gen.xml:358`; Arm ARM K1.2.17.11.1 and
K1.2.17.10.1, p. K1-16824, for the loads, and K1.2.17.24.1, p. K1-16829, for the store).
The statement is for every `op`, so it speaks for all three instructions. Nothing is said
about the unsigned-offset form, which has no writeback: there `rn = rt` is allowed
(`decode_39400021`). -/
theorem decode_loadStoreImm_wellFormed {word : BitVec 32} {op : LoadStoreOp} {rt rn : Reg}
    {index : IndexMode} (h : decode word = some (.loadStoreImm op rt rn index)) :
    (∀ imm12, index ≠ .unsignedOffset imm12) → ¬ (rn = rt ∧ rn ≠ 31#5) :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_loadStoreImm_wellFormed h

end Silmaril.Machine.AArch64
