module

public import Silmaril.Machine.AArch64.Decode.Defs
import Silmaril.Proofs.Machine.AArch64.Decode.WellFormed

/-!
# AArch64 decoder: what `decode` gives for given words and for whole classes

* **Field helpers.** `Width.ofSf_zero`, `Width.ofSf_one` (`datasize = 32 << UInt(sf)`),
  `AddSubOp.ofOp_zero`, `AddSubOp.ofOp_one`, and `decodeShift_lsl`, `decodeShift_lsr`,
  `decodeShift_asr`, `decodeShift_ror` (Arm's `DecodeShift`).
* **Fixture words.** `decode_2b010000`, `decode_5a9f3000`, `decode_d65f03c0`,
  `decode_6b01001f`, `decode_6b02001f`, `decode_1a82d000`, `decode_cb000020`: the seven
  words of the pinned listing `tools/aarch64-difftest/fixtures/pinned/words.txt` that lie
  in the modelled classes (the other eight are later tasks).
* **Non-zero shifts.** `decode_8b020c20`, `decode_6b857c83`, `decode_ab48fce6`,
  `decode_8b008000`, including the largest 32-bit amount (31) and a 64-bit amount of 32.
* **Words that give `none`.** `decode_0bc00000`, `decode_ebc10000`, `decode_0b008000`
  (add/subtract UNDEFINED), `decode_0b200000` (extended register, not modelled),
  `decode_7a9f3000`, `decode_5a9f3800` (conditional select UNALLOCATED),
  `decode_5a9f3400`, `decode_1a82d400` (CSNEG, CSINC: not modelled), `decode_d65f03c1`
  (branch register UNALLOCATED), `decode_d61f03c0` (BR: not modelled).
* **Diagram form.** For every word written as its encoding diagram with free fields:
  `decode_addSubShifted_shift_eq_three` and `decode_addSubShifted_w32_imm6_high` (the two
  UNDEFINED cases of add/subtract give `none`), `decode_addSubShifted_w64`,
  `decode_addSubShifted_w32` (every other add/subtract word decodes to its fields),
  `decode_csel`, `decode_csinv`, `decode_ret`.
* **Well-formed results.** `decode_addSubShifted_wellFormed`: a decoded add/subtract
  instruction never has the ROR shift, and at 32 bits its amount is below 32.

The field helpers are `@[simp]`. The concrete words are checked by `decide`. The
diagram-form proofs push each `extractLsb'` cut through the appends with
`BitVec.extractLsb'_append_eq_of_le` and `BitVec.extractLsb'_append_eq_of_add_le`, side
conditions by `omega`, then finish with `simp`. (With `BitVec.extractLsb'_append_eq_ite`,
as in the RV64 decoder, `simp` exceeds its step limit on the ten-field add/subtract
words.) The proof of `decode_addSubShifted_wellFormed` is in
`Silmaril.Proofs.Machine.AArch64.Decode.WellFormed`.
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

/-- `CMP W0, W2` (`clamp_i32`). -/
theorem decode_6b02001f :
    decode 0x6b02001f#32 = some (.addSubShifted .w32 .sub true 31#5 0#5 2#5 .lsl 0#6) := by
  decide

/-- `CSEL W0, W0, W2, LE` (`clamp_i32`). -/
theorem decode_1a82d000 :
    decode 0x1a82d000#32 = some (.condSelect .w32 .csel 0#5 0#5 2#5 0b1101#4) := by
  decide

/-- `SUB X0, X1, X0` (`strlen`). -/
theorem decode_cb000020 :
    decode 0xcb000020#32 = some (.addSubShifted .w64 .sub false 0#5 1#5 0#5 .lsl 0#6) := by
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

/-! ## Diagram form: every word of a class -/

/-- Every add/subtract (shifted register) word with `shift = 11` gives `none` (UNDEFINED). -/
theorem decode_addSubShifted_shift_eq_three (sf op s : BitVec 1) (rm : Reg) (imm6 : BitVec 6)
    (rn rd : Reg) :
    decode (sf ++ op ++ s ++ 0b01011#5 ++ 0b11#2 ++ 0#1 ++ rm ++ imm6 ++ rn ++ rd) = none := by
  simp (disch := omega) only [decode, decodeAddSubShifted, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le]
  simp

/-- Every 32-bit add/subtract (shifted register) word with `imm6[5] = 1` (an amount of 32
or more) gives `none` (UNDEFINED). -/
theorem decode_addSubShifted_w32_imm6_high (op s : BitVec 1) (shift : BitVec 2) (rm : Reg)
    (imm5 : BitVec 5) (rn rd : Reg) :
    decode (0#1 ++ op ++ s ++ 0b01011#5 ++ shift ++ 0#1 ++ rm ++ (1#1 ++ imm5) ++ rn ++ rd)
      = none := by
  simp (disch := omega) only [decode, decodeAddSubShifted, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp

/-- Every 64-bit add/subtract (shifted register) word with `shift ≠ 11` decodes to its
fields. -/
theorem decode_addSubShifted_w64 (op s : BitVec 1) (shift : BitVec 2) (rm : Reg)
    (imm6 : BitVec 6) (rn rd : Reg) (hshift : shift ≠ 0b11#2) :
    decode (1#1 ++ op ++ s ++ 0b01011#5 ++ shift ++ 0#1 ++ rm ++ imm6 ++ rn ++ rd)
      = some (.addSubShifted .w64 (AddSubOp.ofOp op) (s == 1#1) rd rn rm (decodeShift shift)
          imm6) := by
  simp (disch := omega) only [decode, decodeAddSubShifted, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le]
  simp [hshift, Width.ofSf]

/-- Every 32-bit add/subtract (shifted register) word with `shift ≠ 11` and `imm6[5] = 0`
(an amount below 32) decodes to its fields. -/
theorem decode_addSubShifted_w32 (op s : BitVec 1) (shift : BitVec 2) (rm : Reg)
    (imm5 : BitVec 5) (rn rd : Reg) (hshift : shift ≠ 0b11#2) :
    decode (0#1 ++ op ++ s ++ 0b01011#5 ++ shift ++ 0#1 ++ rm ++ (0#1 ++ imm5) ++ rn ++ rd)
      = some (.addSubShifted .w32 (AddSubOp.ofOp op) (s == 1#1) rd rn rm (decodeShift shift)
          (0#1 ++ imm5)) := by
  simp (disch := omega) only [decode, decodeAddSubShifted, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hshift, Width.ofSf]

/-- Every CSEL word (`op = 0`, `S = 0`, `op2 = 00`) decodes to its fields. -/
theorem decode_csel (sf : BitVec 1) (rm : Reg) (cond : BitVec 4) (rn rd : Reg) :
    decode (sf ++ 0#1 ++ 0#1 ++ 0b11010100#8 ++ rm ++ cond ++ 0b00#2 ++ rn ++ rd)
      = some (.condSelect (Width.ofSf sf) .csel rd rn rm cond) := by
  simp (disch := omega) only [decode, decodeCondSelect, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le]
  simp

/-- Every CSINV word (`op = 1`, `S = 0`, `op2 = 00`) decodes to its fields. -/
theorem decode_csinv (sf : BitVec 1) (rm : Reg) (cond : BitVec 4) (rn rd : Reg) :
    decode (sf ++ 1#1 ++ 0#1 ++ 0b11010100#8 ++ rm ++ cond ++ 0b00#2 ++ rn ++ rd)
      = some (.condSelect (Width.ofSf sf) .csinv rd rn rm cond) := by
  simp (disch := omega) only [decode, decodeCondSelect, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le]
  simp

/-- Every RET word (`opc = 0010`, `op2 = 11111`, `op3 = 000000`, `op4 = 00000`) decodes to
`.ret Rn`. -/
theorem decode_ret (rn : Reg) :
    decode (0b1101011#7 ++ 0b0010#4 ++ 0b11111#5 ++ 0#6 ++ rn ++ 0#5) = some (.ret rn) := by
  simp (disch := omega) only [decode, decodeRet, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le]
  simp

/-! ## Well-formed results -/

/-- `decode` never produces an add/subtract instruction with the ROR shift, nor a 32-bit
one with an amount of 32 or more (the two UNDEFINED cases of the Decode section). -/
theorem decode_addSubShifted_wellFormed {word : BitVec 32} {w : Width} {op : AddSubOp}
    {setFlags : Bool} {rd rn rm : Reg} {shift : ShiftType} {amount : BitVec 6}
    (h : decode word = some (.addSubShifted w op setFlags rd rn rm shift amount)) :
    shift ≠ .ror ∧ (w = .w32 → amount.toNat < 32) :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_addSubShifted_wellFormed h

end Silmaril.Machine.AArch64
