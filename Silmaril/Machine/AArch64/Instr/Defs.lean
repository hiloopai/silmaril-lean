module

public import Silmaril.Machine.AArch64.State.Defs

/-!
# AArch64 instructions: the decoded form of the modelled A64 words

`Instr` is what `decode` (module `Silmaril.Machine.AArch64.Decode.Defs`) returns for an
A64 word it models: ADD, ADDS, SUB and SUBS (shifted register), CSEL and CSINV, ORR (shifted
register), B.cond, RET, CBZ and CBNZ, MOVZ, NOP, LDRB (immediate), BRK, ADD (immediate),
and LDR and STR (immediate). Each constructor keeps the fields the instruction page's Decode section
computes, plus the class-table fields that each page fixes: `op` and `S` (as `setFlags`)
for add/subtract (shifted register), `op` and `op2` (as `CondSelOp`) for conditional select,
`opc` and `N` (as `LogicalShiftedOp`) for logical (shifted register), `op` (as
`CompareBranchOp`) for compare and branch, `opc` (as `MoveWideOp`) for move wide, `size`,
`VR` and `opc` (as `LoadStoreOp`) for the load/store register (immediate) classes, `op` and
`S` (as `AddSubImmOp`) for add/subtract (immediate). Fields are in assembly order, with
register numbers kept as the 5-bit `Reg` fields. Six fields are kept as they are in the
word and not as the Decode section computes them:

* `imm19` of B.cond, CBZ and CBNZ: the offset `SignExtend{}(imm19::'00')` is computed when
  the instruction is executed (`branchOffset` in `Silmaril.Machine.AArch64.Step.Defs`);
* `hw` of MOVZ: the position `pos = UInt(hw) << 4` is computed at execution
  (`moveWideValue`);
* `imm12` and `imm9` of LDRB, LDR and STR, inside `IndexMode`: the offset
  `LSL(ZeroExtend{64}(imm12), scale)` or `SignExtend{}(imm9)` is computed at execution
  (`IndexMode.offset`), with `scale` 0 for LDRB, 2 for a 32-bit and 3 for a 64-bit LDR or
  STR (`LoadStoreOp.scale`);
* `imm12` and `sh` (as `shift12`) of ADD (immediate): the immediate
  `if sh == '0' then Zeros{12}::imm12 else imm12::Zeros{12}` is computed at execution
  (`addSubImmValue`).

Sources (Arm A64 ISA XML 2026-09, Arm ARM DDI 0487 M.d):

* ADD, ADDS, SUB, SUBS (shifted register): `add_addsub_shift.xml`, `adds_addsub_shift.xml`,
  `sub_addsub_shift.xml`, `subs_addsub_shift.xml`; Arm ARM C6.2.6, C6.2.11, C6.2.458,
  C6.2.465.
* CSEL, CSINV: `csel.xml`, `csinv.xml`; Arm ARM C6.2.138, C6.2.142.
* ORR (shifted register): `orr_log_shift.xml`; Arm ARM C6.2.302.
* B.cond: `b_cond.xml`; Arm ARM C6.2.34.
* RET: `ret.xml`; Arm ARM C6.2.338.
* CBZ, CBNZ: `cbz.xml`, `cbnz.xml`; Arm ARM C6.2.78 (p. C6-1943), C6.2.77 (p. C6-1942).
* MOVZ: `movz.xml`; Arm ARM C6.2.285 (pp. C6-2453 to C6-2454).
* NOP: `nop.xml`; Arm ARM C6.2.299 (p. C6-2483).
* LDRB (immediate): `ldrb_imm.xml`; Arm ARM C6.2.220 (pp. C6-2313 to C6-2315); the
  addressing modes, Arm ARM C1.3.3 (p. C1-355).
* BRK: `brk.xml`; Arm ARM C6.2.49 (p. C6-1887).
* ADD (immediate): `add_addsub_imm.xml`; Arm ARM C6.2.5 (pp. C6-1813 to C6-1814).
* LDR (immediate): `ldr_imm_gen.xml`; Arm ARM C6.2.216 (pp. C6-2303 to C6-2305).
* STR (immediate): `str_imm_gen.xml`; Arm ARM C6.2.415 (pp. C6-2728 to C6-2730).
* `ShiftType`: `shared_pseudocode.xml`, `ShiftType` and `DecodeShift`.

Aliases are disassembly names only and have no constructor: CMP (C6.2.97) is SUBS with
`Rd = 31`, CMN (C6.2.94) is ADDS with `Rd = 31`, NEG (C6.2.295) is SUB with `Rn = 31`,
NEGS (C6.2.296) is SUBS with `Rn = 31` and `Rd ≠ 31`, CINV (C6.2.87) and CSETM
(C6.2.140) are CSINV with conditions on `Rn`, `Rm` and `cond`, MOV (register)
(C6.2.282) is ORR (shifted register) with `Rn = 31`, `shift = 00` and `imm6 = 000000`,
MOV (wide immediate) (C6.2.280, p. C6-2444) is MOVZ unless `imm16` is zero and `hw` is not
`00` (`movz.xml:20-22`), and MOV (to/from SP) (C6.2.278, p. C6-2441) is ADD (immediate)
with `sh = 0`, `imm12 = 000000000000` and `Rd = 31` or `Rn = 31`
(`add_addsub_imm.xml:30`).

The fields of `addSubShifted` follow the arguments of sail-arm's shared execute function
`execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg` (`instrs64.sail:434`). The
fields of `condSelect` follow the arguments of
`execute_aarch64_instrs_integer_conditional_select` (`:10051`), with its
`(else_inv, else_inc)` folded into `CondSelOp`, of which only `(false, false)` = CSEL and
`(true, false)` = CSINV are modelled. The fields of `logicalShifted` follow the arguments
of `execute_aarch64_instrs_integer_logical_shiftedreg` (`:1757`), with its
`(op, invert, setflags)` folded into `LogicalShiftedOp`, of which only
`(LogicalOp_ORR, false, false)` = ORR is modelled. The fields of `compareBranch` follow the
arguments of `execute_aarch64_instrs_branch_conditional_compare` (`:6576`),
`(datasize, iszero, offset, t)`, with `iszero` as `CompareBranchOp` (`.cbz` is `true`) and
`imm19` kept in place of `offset`. The fields of `moveWide` follow the arguments of
`execute_aarch64_instrs_integer_ins_ext_insert_movewide` (`:38723`),
`(d, datasize, imm, opcode, pos)`, with `opcode` as `MoveWideOp` (only `MoveWideOp_Z` is
modelled) and `hw` kept in place of `pos`. The fields of `addSubImm` follow the arguments
of `execute_aarch64_instrs_integer_arithmetic_add_sub_immediate` (`:585-613`),
`(d, datasize, imm, n, setflags, sub_op)`, with `imm12` and `shift12` kept in place of `imm`
and `(setflags, sub_op)` folded into `AddSubImmOp`, of which only `(false, false)` = ADD is
modelled. All six at revision `329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`. The sail-arm
licence (BSD 3-Clause Clear) is retained in `NOTICES/sail-arm/LICENSE`.

The fields of `bCond` are those of the word (`b_cond.xml:31-55`), not the arguments of a
Sail function. The same holds for `loadStoreImm`, `nop` and `brk` (`brk.xml:33-65`; Sail's
`execute_aarch64_instrs_system_exceptions_debug_breakpoint`, `:4119-4123`, has the one
argument `comment`, which its decode function, `:4125-4133`, sets to `imm16`). Sail's
`execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx` (`:32821`) has
thirteen arguments. Of these, `(datasize, memop, regsize, is_signed)` correspond to
`LoadStoreOp` (`.ldrb` is `(8, MemOp_LOAD, 32, false)`, `.ldr .w32` is
`(32, MemOp_LOAD, 32, false)`, `.ldr .w64` is `(64, MemOp_LOAD, 64, false)`, and `.str` is
the same with `MemOp_STORE`), `(offset, postindex, wback)` to `IndexMode`, `n` and `t` to
`rn` and `rt`, and `nontemporal`, `tagchecked`, `rt_unknown` and `wb_unknown` to nothing.

This is a handwritten model. It follows the Arm text; it makes no claim of equivalence
with the ASL or with Sail.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

/-- Arm's `ShiftType` (`shared_pseudocode.xml`, `type ShiftType`), the shift applied to the
second source register. `DecodeShift` maps the 2-bit `shift` field to it: `00` LSL,
`01` LSR, `10` ASR, `11` ROR.

`.ror` is decoded for the logical (shifted register) class, of which ORR is modelled.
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

/-- The modelled instruction of the logical (shifted register) class
(`encodingindex.xml`, class `log_shift`): ORR, `opc = 01` and `N = 0`. The other seven
instructions of the class are not modelled: AND (`opc = 00`, `N = 0`), BIC (`00`, `1`), ORN
(`01`, `1`), EOR (`10`, `0`), EON (`10`, `1`), ANDS (`11`, `0`) and BICS (`11`, `1`).

This is not Arm's `LogicalOp` (`shared_pseudocode.xml:15708`), an enumeration of the three
values `LogicalOp_AND`, `LogicalOp_EOR` and `LogicalOp_ORR`. One value here stands for one
instruction page: in Sail's terms it folds `(op, invert, setflags)` into one value
(`invert = N == 1`, `setflags = opc == 11`), and ORR is `(LogicalOp_ORR, false, false)`. -/
inductive LogicalShiftedOp where
  /-- ORR (`opc = 01`, `N = 0`): `Rd = Rn OR ShiftReg(Rm, shift, amount)`. -/
  | orr
deriving DecidableEq, Repr

/-- CBZ or CBNZ, the `op` bit (bit 24) of the class compare and branch (immediate)
(`encodingindex.xml:76087-76153`, class `compbranch`; Arm ARM C4.1, p. C4-819): `0` for
CBZ, `1` for CBNZ. In Sail's terms it is `iszero` (`instrs64.sail:6576`): `.cbz` is
`true`. -/
inductive CompareBranchOp where
  /-- CBZ (`op = 0`, `cbz.xml`; Arm ARM C6.2.78): branch if the register is zero. -/
  | cbz
  /-- CBNZ (`op = 1`, `cbnz.xml`; Arm ARM C6.2.77): branch if the register is not zero. -/
  | cbnz
deriving DecidableEq, Repr

/-- The modelled instruction of the class move wide (immediate)
(`encodingindex.xml:75808-75915`, class `movewide`; Arm ARM C4.1, p. C4-808): MOVZ,
`opc = 10`. The other two instructions of the class are not modelled: MOVN (`opc = 00`) and
MOVK (`opc = 11`); `opc = 01` is unallocated.

Arm's own enumeration of this name (`shared_pseudocode.xml:18427`) has three values,
`MoveWideOp_N`, `MoveWideOp_Z` and `MoveWideOp_K`. Here only the second has a
constructor. -/
inductive MoveWideOp where
  /-- MOVZ (`opc = 10`, `movz.xml`; Arm ARM C6.2.285): the register gets the 16-bit
  immediate at bit position `16 * hw`, and zeros everywhere else. -/
  | movz
deriving DecidableEq, Repr

/-- The modelled instructions of the three load/store register (immediate) classes
(`encodingindex.xml:86623-86866` post-indexed, `86867-87110` pre-indexed, `87986-88216`
unsigned immediate; Arm ARM C4.1: the class headings are on pp. C4-907, C4-909 and C4-925,
and the rows of LDR and STR on pp. C4-908, C4-909 and C4-926), by the class-table fields
`size [31:30]`, `VR [26]` and `opc [23:22]`:

* LDRB: `size = 00`, `VR = 0`, `opc = 01`;
* LDR: `size = 1x`, `VR = 0`, `opc = 01`, with `size = 10` the 32-bit and `size = 11` the
  64-bit form;
* STR: `size = 1x`, `VR = 0`, `opc = 00`, with the same two sizes.

The other rows of the three classes are not modelled: STRB, LDRSB, LDRH, STRH, LDRSH,
LDRSW, PRFM and the SIMD&FP rows (`VR = 1`) among them.

For LDR and STR the width `w` is the data size, `datasize = 8 << scale` with
`scale = UInt(size)` (`ldr_imm_gen.xml:299`, `:358`; `str_imm_gen.xml:293`, `:352`): 32 or
64 bits, that is 4 or 8 bytes. For LDR it is also the size of the register write,
`regsize = if datasize == 64 then 64 else 32` (`ldr_imm_gen.xml:359`).

In Sail's terms one value here stands for `(datasize, memop, regsize, is_signed)`
(`instrs64.sail:32821`): `.ldrb` is `(8, MemOp_LOAD, 32, false)`, `.ldr w` is
`(w, MemOp_LOAD, w, false)` and `.str w` is `(w, MemOp_STORE, w, false)`. -/
inductive LoadStoreOp where
  /-- LDRB (immediate) (`ldrb_imm.xml`; Arm ARM C6.2.220): load one byte, zero-extend it to
  32 bits and write it to `Wt`. -/
  | ldrb
  /-- LDR (immediate) (`ldr_imm_gen.xml`; Arm ARM C6.2.216): load four bytes (`.w32`) or
  eight bytes (`.w64`) and write them to `Wt` or `Xt`. A 32-bit load clears bits 63:32 of
  the register. -/
  | ldr (w : Width)
  /-- STR (immediate) (`str_imm_gen.xml`; Arm ARM C6.2.415): store the four bytes of `Wt`
  (`.w32`) or the eight bytes of `Xt` (`.w64`) to memory. -/
  | str (w : Width)
deriving DecidableEq, Repr

/-- The modelled instruction of the class add/subtract (immediate)
(`encodingindex.xml:75025-75134`, class `addsub_imm`; Arm ARM C4.1, p. C4-806): ADD, `op = 0`
and `S = 0`. The other three instructions of the class are not modelled: ADDS (`op = 0`,
`S = 1`), SUB (`1`, `0`) and SUBS (`1`, `1`).

One value here stands for the two class-table fields `op` and `S`. In Sail's terms it folds
`(setflags, sub_op)` into one value (`instrs64.sail:585-613`): ADD is `(false, false)`. It
is not `AddSubOp` with a flag, as for add/subtract (shifted register), because the pages
differ in more than the operation: ADD (immediate) and SUB (immediate) write the stack
pointer when `Rd` is 31, where ADDS and SUBS (immediate) write with `X{}`. -/
inductive AddSubImmOp where
  /-- ADD (immediate) (`op = 0`, `S = 0`, `add_addsub_imm.xml`; Arm ARM C6.2.5): the register
  `Rn` plus the immediate, with no flag write. -/
  | add
deriving DecidableEq, Repr

/-- The three encoding classes of the LDRB (immediate) page, with the offset field as it is
in the word (`ldrb_imm.xml:53-94`, `:123-164`, `:193-227`; Arm ARM C1.3.3, p. C1-355). The
Decode section of each class sets `wback`, `postindex` and `offset` (`ldrb_imm.xml:108-110`,
`:178-180`, `:241-243`); the offset is computed from the field when the instruction is
executed (`IndexMode.offset` in `Silmaril.Machine.AArch64.Step.Defs`).

The pages of LDR and STR (immediate) have the same three classes with the same fields
(`ldr_imm_gen.xml:52-89`, `:141-178`, `:230-260`; `str_imm_gen.xml:46-83`, `:135-172`,
`:224-254`), and their Decode sections set the same three values (`ldr_imm_gen.xml:126-129`,
`:215-218`, `:297-300`; `str_imm_gen.xml:120-123`, `:209-212`, `:291-294`). The one
difference is the scale of the unsigned offset, below. The quotations at the constructors
are those of LDRB.

In Sail's terms one value here stands for `(offset, postindex, wback)`
(`instrs64.sail:32821`). -/
inductive IndexMode where
  /-- Unsigned offset, `[Xn, #pimm]` (`ldrb_imm.xml:241-243`):

  ```
  var wback : boolean = FALSE;
  let postindex : boolean = FALSE;
  let offset : bits(64) = LSL(ZeroExtend{64}(imm12), 0);
  ```

  For LDRB the address is the base plus `imm12`, a number from 0 to 4095; the base register
  is not written. The shift amount in `LSL(…, 0)` is the scale of the access, and the scale
  of LDRB is 0: a byte. LDR and STR have
  `let offset : bits(64) = LSL(ZeroExtend{64}(imm12), scale);` with
  `let scale : integer{} = UInt(size);` (`ldr_imm_gen.xml:299-300`,
  `str_imm_gen.xml:293-294`): the offset is `imm12` times 4 for a 32-bit and times 8 for a
  64-bit access. A scaled offset "is encoded as a multiple of the transfer size" (Arm ARM
  C1.3.3, p. C1-356). The field here is `imm12` as it is in the word, **not scaled**:
  `LDR X1, [X0, #8]` has `imm12 = 1`, and `LDR W1, [X0, #8]` has `imm12 = 2`. The scale
  comes from the instruction (`LoadStoreOp.scale` in
  `Silmaril.Machine.AArch64.Step.Defs`). -/
  | unsignedOffset (imm12 : BitVec 12)
  /-- Pre-index, `[Xn, #simm]!` (`ldrb_imm.xml:178-180`):

  ```
  var wback : boolean = TRUE;
  let postindex : boolean = FALSE;
  let offset : bits(64) = SignExtend{}(imm9);
  ```

  The address is the base plus `imm9`, a signed number from -256 to 255, and the base
  register is written with that address. The offset is in bytes for LDR and STR too: it is
  not scaled. -/
  | preIndex (imm9 : BitVec 9)
  /-- Post-index, `[Xn], #simm` (`ldrb_imm.xml:108-110`):

  ```
  var wback : boolean = TRUE;
  let postindex : boolean = TRUE;
  let offset : bits(64) = SignExtend{}(imm9);
  ```

  The address is the base, and the base register is then written with the base plus
  `imm9`, a signed number from -256 to 255, in bytes for LDR and STR too. -/
  | postIndex (imm9 : BitVec 9)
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
  /-- ORR (shifted register) (`orr_log_shift.xml`; Arm ARM C6.2.302):
  `Rd = Rn OR ShiftReg(Rm, shift, amount)`. No flag is written.

  `w` is `datasize = 32 << UInt(sf)`. `amount` is `imm6` unchanged
  (`shift_amount = UInt(imm6)`). All four shifts are allowed, ROR too. `decode` never
  produces a 32-bit instruction with `amount ≥ 32`: that is UNDEFINED in the Decode section
  (`decode_logicalShifted_wellFormed` in `Silmaril.Machine.AArch64.Decode.Thms`).

  Alias: MOV (register) (C6.2.282) is ORR with `rn = 31`, `shift = .lsl` and `amount = 0`
  (`orr_log_shift.xml:31`); for example `MOV W0, W1` is `.logicalShifted .w32 .orr 0 31 1
  .lsl 0`. All three registers use `X{}`, so 31 is the zero register. -/
  | logicalShifted (w : Width) (op : LogicalShiftedOp) (rd rn rm : Reg)
      (shift : ShiftType) (amount : BitVec 6)
  /-- B.cond (`b_cond.xml`; Arm ARM C6.2.34): if `cond` holds, branch to the address of this
  instruction plus the offset; otherwise go on with the next instruction.

  `cond` is the 4-bit condition field unchanged. `imm19` is the field of the word, also
  unchanged: the offset is `imm19` times 4 as a signed number, `SignExtend{}(imm19::'00')`
  in the Decode section (`b_cond.xml:68`). For example `B.LT` to the address 16 bytes after
  the instruction is `.bCond 0b1011#4 4#19`. No register is read or written. -/
  | bCond (cond : BitVec 4) (imm19 : BitVec 19)
  /-- RET (`ret.xml`; Arm ARM C6.2.338): branch to the address in register `rn`, with a
  hint that this is a subroutine return. The assembler default is `RET X30`. `rn` is read
  with `X{}`, so 31 is the zero register. -/
  | ret (rn : Reg)
  /-- CBZ, CBNZ (`cbz.xml`, `cbnz.xml`; Arm ARM C6.2.78, p. C6-1943, and C6.2.77,
  p. C6-1942): compare register `rt` with zero; CBZ branches if it is zero, CBNZ if it is
  not, to the address of this instruction plus the offset; otherwise go on with the next
  instruction. "This instruction does not affect condition flags." (`cbz.xml:19`.)

  `w` is `datasize = 32 << UInt(sf)`: at 32 bits only bits 31:0 of the register are
  compared. `imm19` is the field of the word, unchanged: the offset is `imm19` times 4 as a
  signed number, `SignExtend{}(imm19::'00')` in the Decode section (`cbz.xml:87`,
  `cbnz.xml:87`). For example `CBZ W1` to the address 24 bytes after the instruction is
  `.compareBranch .w32 .cbz 1 6#19`. `rt` is read with `X{}`, so 31 is the zero register:
  `CBZ WZR` always branches. No register is written. -/
  | compareBranch (w : Width) (op : CompareBranchOp) (rt : Reg) (imm19 : BitVec 19)
  /-- MOVZ (`movz.xml`; Arm ARM C6.2.285, pp. C6-2453 to C6-2454): `Rd` gets `imm16` at bit
  position `16 * hw` and zeros everywhere else. No flag is written.

  `w` is `datasize = 32 << UInt(sf)`. `imm16` and `hw` are the fields of the word,
  unchanged: the Decode section has `pos = UInt(hw) << 4` (`movz.xml:102`). `decode` never
  produces a 32-bit instruction with `hw ≥ 2`: that is UNDEFINED in the Decode section
  (`movz.xml:97`; `decode_moveWide_wellFormed` in `Silmaril.Machine.AArch64.Decode.Thms`).

  Alias: MOV (wide immediate) (C6.2.280, p. C6-2444) is MOVZ unless `imm16` is zero and
  `hw` is not `00` (`movz.xml:20-22`); for example `MOV X0, #0` is
  `.moveWide .w64 .movz 0 0#16 0#2`. `rd` is written with `X{}`, so 31 is the zero
  register. -/
  | moveWide (w : Width) (op : MoveWideOp) (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2)
  /-- NOP (`nop.xml`; Arm ARM C6.2.299, p. C6-2483): "This instruction does nothing, other
  than advance the value of the program counter by 4." (`nop.xml:13-14`.) It has no
  field: it is the one word `d503201f`. -/
  | nop
  /-- LDRB (immediate) (`ldrb_imm.xml`; Arm ARM C6.2.220, pp. C6-2313 to C6-2315): "This
  instruction loads a byte from memory, zero-extends it, and writes the result to a
  register." (`ldrb_imm.xml:14-16`; p. C6-2313.) The address comes from the base register
  `rn` and the offset of `index`; the pre-index and post-index forms also write the base
  register.

  The base `rn` is read, and written back, with 31 as the stack pointer
  (`ldrb_imm.xml:309-314`, `:329-333`). The target `rt` is written with `X{32}`, so for it
  31 is the zero register, and bits 63:32 of the register become zero (Arm ARM C1.2.6.1,
  p. C1-351). For example `LDRB W2, [X1, #1]!` is `.loadStoreImm .ldrb 2 1 (.preIndex 1)`.

  `decode` never produces a pre-index or post-index instruction with `rn = rt` unless that
  register is 31: with writeback and `n == t && n != 31` the load is CONSTRAINED
  UNPREDICTABLE (`ldrb_imm.xml:290`; Arm ARM K1.2.17.11.1, p. K1-16824;
  `decode_loadStoreImm_wellFormed` in `Silmaril.Machine.AArch64.Decode.Thms`).

  **LDR (immediate)** (`ldr_imm_gen.xml`; Arm ARM C6.2.216, pp. C6-2303 to C6-2305), `op` is
  `.ldr w`: "This instruction loads a word or doubleword from memory and writes it to a
  register." (`ldr_imm_gen.xml:13-14`.) The registers are as for LDRB: the base `rn` has 31
  as the stack pointer (`ldr_imm_gen.xml:384-389`, `:404-408`), and the target `rt` is
  written with `X{regsize}`, so for it 31 is the zero register and a 32-bit load clears
  bits 63:32. "The Unsigned offset variant scales the immediate offset value by the size of
  the value accessed before adding it to the base register value."
  (`ldr_imm_gen.xml:19-20`.) For example `LDR X1, [X0]` is
  `.loadStoreImm (.ldr .w64) 1 0 (.unsignedOffset 0)`, and `LDR X30, [SP], #16` is
  `.loadStoreImm (.ldr .w64) 30 31 (.postIndex 16)`.

  **STR (immediate)** (`str_imm_gen.xml`; Arm ARM C6.2.415, pp. C6-2728 to C6-2730), `op` is
  `.str w`: "This instruction stores a word or a doubleword from a register to memory."
  (`str_imm_gen.xml:13-14`.) Here `rt` is the register that is stored. It is read with
  `X{datasize}(t)` (`str_imm_gen.xml:392`), so for it 31 is the zero register: `STR XZR`
  stores zeros, not the stack pointer. The base `rn` has 31 as the stack pointer
  (`str_imm_gen.xml:377-382`, `:401-405`). For example `STR X30, [SP, #-16]!` is
  `.loadStoreImm (.str .w64) 30 31 (.preIndex 0x1f0)`.

  For LDR and STR too, `decode` never produces a pre-index or post-index instruction with
  `rn = rt` unless that register is 31 (`ldr_imm_gen.xml:365`, `str_imm_gen.xml:358`; Arm
  ARM K1.2.17.10.1, p. K1-16824, for the load and K1.2.17.24.1, p. K1-16829, for the
  store). -/
  | loadStoreImm (op : LoadStoreOp) (rt rn : Reg) (index : IndexMode)
  /-- BRK (`brk.xml`; Arm ARM C6.2.49, p. C6-1887): "This instruction generates a Breakpoint
  Instruction exception. The PE records the exception in ESR_ELx, using the EC value 0x3C,
  and captures the value of the immediate argument in ESR_ELx.ISS." (`brk.xml:13-17`.)

  `imm16` is the field of the word, bits 20:5 (`brk.xml:33-65`), unchanged: the Decode
  section has `let comment : bits(16) = imm16;` (`brk.xml:76`), and the Operation section
  is `AArch64_SoftwareBreakpoint(comment);` (`brk.xml:95`). It is "a 16-bit unsigned
  immediate, in the range 0 to 65535" (`brk.xml:72`). For example `BRK #1000` is
  `.brk 1000#16`. There is no register field. -/
  | brk (imm16 : BitVec 16)
  /-- ADD (immediate) (`add_addsub_imm.xml`; Arm ARM C6.2.5, pp. C6-1813 to C6-1814): "This
  instruction adds a register value and an optionally-shifted immediate value, and writes
  the result to the destination register." (`add_addsub_imm.xml:15-16`.) No flag is written.

  `w` is `datasize = 32 << UInt(sf)`. `op` stands for the class-table fields `op` and `S`
  (`AddSubImmOp`; `.add` is `op = 0`, `S = 0`). `imm12` and `shift12` are the fields `imm12`
  and `sh` of the word (`add_addsub_imm.xml:48-78`), `shift12` being `sh == '1'`: the Decode
  section has (`add_addsub_imm.xml:113`)

  ```
  let imm : bits(24) = if sh == '0' then Zeros{12}::imm12 else imm12::Zeros{12};
  ```

  and this value is computed when the instruction is executed (`addSubImmValue` in
  `Silmaril.Machine.AArch64.Step.Defs`). So `imm12` is a number from 0 to 4095, and with
  `shift12` it is multiplied by 4096 (`LSL #12`). The class has no UNDEFINED case.

  **Both registers use the stack pointer for 31** (`add_addsub_imm.xml:188`, `:194-198`;
  Arm ARM C1.2.6.1, p. C1-351): the source `rn` is read with `SP{datasize}()` and the
  destination `rd` is written with `SP{64}() = ZeroExtend{64}(result)`. In add/subtract
  (shifted register), 31 is the zero register in every position. For example
  `ADD X0, SP, #16` is `.addSubImm .w64 .add 0 31 16 false`, and `ADD SP, SP, #16` is
  `.addSubImm .w64 .add 31 31 16 false`.

  Alias: MOV (to/from SP) (C6.2.278, p. C6-2441) is ADD (immediate) with `sh = 0`,
  `imm12 = 0` and `rd = 31` or `rn = 31` (`add_addsub_imm.xml:30`); for example `MOV X29, SP` is
  `.addSubImm .w64 .add 29 31 0 false`. -/
  | addSubImm (w : Width) (op : AddSubImmOp) (rd rn : Reg) (imm12 : BitVec 12)
      (shift12 : Bool)
deriving DecidableEq, Repr

end Silmaril.Machine.AArch64
