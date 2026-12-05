module

public import Silmaril.Machine.AArch64.State.Defs

/-!
# AArch64 instructions: the decoded form of the modelled A64 words

`Instr` is what `decode` (module `Silmaril.Machine.AArch64.Decode.Defs`) returns for an
A64 word it models: ADD, ADDS, SUB and SUBS (shifted register), CSEL and CSINV, and RET.
Each constructor keeps the fields the instruction page's Decode section computes, plus the
class-table fields that each page fixes: `op` and `S` (as `setFlags`) for add/subtract,
`op` and `op2` (as `CondSelOp`) for conditional select. Fields are in assembly order, with
register numbers kept as the 5-bit `Reg` fields.

Sources (Arm A64 ISA XML 2026-09, Arm ARM DDI 0487 M.d):

* ADD, ADDS, SUB, SUBS (shifted register): `add_addsub_shift.xml`, `adds_addsub_shift.xml`,
  `sub_addsub_shift.xml`, `subs_addsub_shift.xml`; Arm ARM C6.2.6, C6.2.11, C6.2.458,
  C6.2.465.
* CSEL, CSINV: `csel.xml`, `csinv.xml`; Arm ARM C6.2.138, C6.2.142.
* RET: `ret.xml`; Arm ARM C6.2.338.
* `ShiftType`: `shared_pseudocode.xml`, `ShiftType` and `DecodeShift`.

Aliases are disassembly names only and have no constructor: CMP (C6.2.97) is SUBS with
`Rd = 31`, CMN (C6.2.94) is ADDS with `Rd = 31`, NEG (C6.2.295) is SUB with `Rn = 31`,
NEGS (C6.2.296) is SUBS with `Rn = 31` and `Rd ≠ 31`, and CINV (C6.2.87) and CSETM
(C6.2.140) are CSINV with conditions on `Rn`, `Rm` and `cond`.

The fields of `addSubShifted` follow the arguments of sail-arm's shared execute function
`execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg` (`instrs64.sail:434`). The
fields of `condSelect` follow the arguments of
`execute_aarch64_instrs_integer_conditional_select` (`:10051`), with its
`(else_inv, else_inc)` folded into `CondSelOp`, of which only `(false, false)` = CSEL and
`(true, false)` = CSINV are modelled. Both at revision
`329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`. The sail-arm licence (BSD 3-Clause Clear) is
retained in `NOTICES/sail-arm/LICENSE`.

This is a handwritten model. It follows the Arm text; it makes no claim of equivalence
with the ASL or with Sail.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

/-- Arm's `ShiftType` (`shared_pseudocode.xml`, `type ShiftType`), the shift applied to the
second source register. `DecodeShift` maps the 2-bit `shift` field to it: `00` LSL,
`01` LSR, `10` ASR, `11` ROR.

`.ror` exists for later instructions (the logical shifted-register class, such as ORR).
Add/subtract (shifted register) never decodes to it: its Decode section makes
`shift == '11'` UNDEFINED. -/
inductive ShiftType where
  /-- Logical shift left (`ShiftType_LSL`, `shift = 00`). -/
  | lsl
  /-- Logical shift right (`ShiftType_LSR`, `shift = 01`). -/
  | lsr
  /-- Arithmetic shift right (`ShiftType_ASR`, `shift = 10`). -/
  | asr
  /-- Rotate right (`ShiftType_ROR`, `shift = 11`); never produced for add/subtract. -/
  | ror
deriving DecidableEq, Repr

/-- Addition or subtraction, the `op` bit (bit 30) of the add/subtract (shifted register)
class: `0` for ADD and ADDS, `1` for SUB and SUBS (`encodingindex.xml`, class
`addsub_shift`). Sail calls it `sub_op`. -/
inductive AddSubOp where
  /-- ADD, ADDS (`op = 0`). -/
  | add
  /-- SUB, SUBS (`op = 1`): the second operand is inverted and the carry-in is 1. -/
  | sub
deriving DecidableEq, Repr

/-- The modelled conditional-select instructions, `op = 0` and `op = 1` with `S = 0` and
`op2 = 00` in the conditional select class (`encodingindex.xml`, class `condsel`). CSINC
and CSNEG (`op2 = 01`) are not modelled. In Sail's terms (`else_inv = op == 1`,
`else_inc = o2 == 1`), CSEL is `(false, false)` and CSINV is `(true, false)`. -/
inductive CondSelOp where
  /-- CSEL (`op = 0`, `op2 = 00`): `Rd = cond ? Rn : Rm`. -/
  | csel
  /-- CSINV (`op = 1`, `op2 = 00`): `Rd = cond ? Rn : NOT(Rm)`. -/
  | csinv
deriving DecidableEq, Repr

/-- A decoded A64 instruction of the modelled slice. Fields are in assembly order: for
example `ADDS W0, W0, W1` is `.addSubShifted .w32 .add true 0 0 1 .lsl 0`. -/
inductive Instr where
  /-- ADD, ADDS, SUB, SUBS (shifted register) (`add_addsub_shift.xml`,
  `adds_addsub_shift.xml`, `sub_addsub_shift.xml`, `subs_addsub_shift.xml`; Arm ARM
  C6.2.6, C6.2.11, C6.2.458, C6.2.465):
  `Rd = Rn op ShiftReg(Rm, shift, amount)`, setting NZCV when `setFlags` (the `S` bit).

  `w` is `datasize = 32 << UInt(sf)`. `amount` is `imm6` unchanged
  (`shift_amount = UInt(imm6)`). `decode` never produces `shift = .ror`, nor a 32-bit
  instruction with `amount ≥ 32`: both are UNDEFINED in the Decode section
  (`decode_addSubShifted_wellFormed` in `Silmaril.Machine.AArch64.Decode.Thms`).

  Aliases: CMP (C6.2.97) is SUBS with `rd = 31`, CMN (C6.2.94) is ADDS with `rd = 31`,
  NEG (C6.2.295) is SUB with `rn = 31`, NEGS (C6.2.296) is SUBS with `rn = 31` and
  `rd ≠ 31`. All three registers use `X{}`, so 31 is the zero register. -/
  | addSubShifted (w : Width) (op : AddSubOp) (setFlags : Bool) (rd rn rm : Reg)
      (shift : ShiftType) (amount : BitVec 6)
  /-- CSEL, CSINV (`csel.xml`, `csinv.xml`; Arm ARM C6.2.138, C6.2.142): if `cond` holds,
  `Rd = Rn`, otherwise `Rd = Rm` (CSEL) or `Rd = NOT(Rm)` (CSINV). `w` is
  `datasize = 32 << UInt(sf)`; `cond` is the 4-bit condition field unchanged.

  Aliases of CSINV: CINV (C6.2.87) when `rm ≠ 31`, `rn ≠ 31`, `cond` is not `111x` and
  `rn = rm`; CSETM (C6.2.140) when `rm = 31`, `rn = 31` and `cond` is not `111x`
  (`csinv.xml:30`, `:34`). All three registers use `X{}`, so 31 is the zero register. -/
  | condSelect (w : Width) (op : CondSelOp) (rd rn rm : Reg) (cond : BitVec 4)
  /-- RET (`ret.xml`; Arm ARM C6.2.338): branch to the address in register `rn`, with a
  hint that this is a subroutine return. The assembler default is `RET X30`. `rn` is read
  with `X{}`, so 31 is the zero register. -/
  | ret (rn : Reg)
deriving DecidableEq, Repr

end Silmaril.Machine.AArch64
