module

public import Silmaril.Machine.AArch64.Instr.Defs

/-!
# AArch64 decoder for the modelled slice

`decode` maps a 32-bit A64 word (Arm ARM B2.9.2: "A64 instructions have a fixed length of
32 bits") to an `Instr`, or to `none`. It decodes three encoding classes:

1. **Add/subtract (shifted register)**, `[28:24] = 01011` and `[21] = 0`: ADD, ADDS, SUB,
   SUBS, all eight `(sf, op, S)` rows (class `addsub_shift`,
   `encodingindex.xml:90094-90210`).
2. **Conditional select**, `[28:21] = 11010100`: CSEL and CSINV only (class `condsel`,
   `encodingindex.xml:90598-90738`).
3. **Unconditional branch (register)**, `[31:25] = 1101011`: RET only (class `branch_reg`,
   `encodingindex.xml:77621-78017`).

Each class decoder cuts the word at the box edges of that class's encoding diagram, then
follows the instruction page's Decode section. A `none` from a class decoder is final.

Sources (Arm A64 ISA XML 2026-09, Arm ARM DDI 0487 M.d): the instruction pages
`add_addsub_shift.xml`, `adds_addsub_shift.xml`, `sub_addsub_shift.xml`,
`subs_addsub_shift.xml`, `csel.xml`, `csinv.xml`, `ret.xml`; the class tables in
`encodingindex.xml`; `DecodeShift` (`aarch64/functions/shiftreg/DecodeShift`,
`shared_pseudocode.xml:20891-20904`); the A64 encoding index, Arm ARM C4.1 (pp. C4-558,
C4-810, C4-817, C4-821).

## Words that decode to `none`

**Reserved** (UNDEFINED, or UNALLOCATED, which Arm ARM C1.1, p. C1-347, makes UNDEFINED):

* add/subtract `shift = 11` (Decode section: `EndOfDecode(Decode_UNDEF)`);
* add/subtract `sf = 0` and `imm6[5] = 1` (Decode section: `EndOfDecode(Decode_UNDEF)`);
* conditional select `S = 1` (`UNALLOCATED_918_condsel`, `encodingindex.xml:90665`);
* conditional select `S = 0`, `op2 = 1x` (`UNALLOCATED_919_condsel`,
  `encodingindex.xml:90658`);
* the branch-register rows marked UNALLOCATED, for example `opc = 00x0`, `op2 = 11111`,
  `op3 = 000000`, `op4 ≠ 00000` (`UNALLOCATED_814_branch_reg`, `encodingindex.xml:77689`)
  and `op2 ≠ 11111` (`UNALLOCATED_802_branch_reg`, `:77681`).

**Not modelled** (allocated, reserved or UNDEFINED in Arm's own tables; this model does
not classify them further): every word outside the three classes; add/subtract (extended
register), bit 21 = 1; CSINC and CSNEG; BR, BLR, the pointer-authentication returns
(`opc = 0010`, `op3 = 00001x`: RETAA, RETAB, RETAASPPCR, RETABSPPCR) and the rest of the
branch-register class.

`none` therefore means "not decoded by this model". It is not a claim that hardware
raises an Undefined Instruction exception (SIGILL) for the word.

## Aliases

Aliases are disassembly names and decode to the instruction they alias: CMP is SUBS with
`Rd = 31`, CMN is ADDS with `Rd = 31` (`subs_addsub_shift.xml:31`,
`adds_addsub_shift.xml:31`); NEG is SUB with `Rn = 31` (`sub_addsub_shift.xml:30`); NEGS is
SUBS with `Rn = 31` and `Rd ≠ 31` (`subs_addsub_shift.xml:35`); CINV and CSETM are CSINV
with conditions on `Rn`, `Rm` and `cond` (`csinv.xml:30`, `:34`).

## Register 31

The decoder stores the 5-bit register number. Whether 31 means the zero register or the
stack pointer is fixed by the instruction semantics (Arm ARM C1.2.6.1). All three classes
read and write their registers through `X{}`, so for them 31 is the zero register.

## Comparison with Sail

The decode clauses were compared with sail-arm revision
`329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`, `instrs64.sail`: add/subtract `455-583`, CSEL
`10077-10098`, CSINV `10127-10148`, RET `4007-4060`. No difference was found.

This is a handwritten model. It follows the Arm text; it makes no claim of equivalence
with the ASL or with Sail.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

/-- The data size from the `sf` bit, `datasize = 32 << UInt(sf)` (the Decode sections of
all four add/subtract pages and of `csel.xml:102`, `csinv.xml:118`): `0` is 32-bit,
`1` is 64-bit. -/
def Width.ofSf (sf : BitVec 1) : Width :=
  if sf = 1#1 then .w64 else .w32

/-- Addition or subtraction from the `op` bit of the add/subtract class (class
`addsub_shift`, `encodingindex.xml:90094-90210`): `0` ADD/ADDS, `1` SUB/SUBS. -/
def AddSubOp.ofOp (op : BitVec 1) : AddSubOp :=
  if op = 1#1 then .sub else .add

/-- Arm's `DecodeShift` (`aarch64/functions/shiftreg/DecodeShift`,
`shared_pseudocode.xml:20891-20904`):

```
case op of
    when '00' =>  return ShiftType_LSL;
    when '01' =>  return ShiftType_LSR;
    when '10' =>  return ShiftType_ASR;
    when '11' =>  return ShiftType_ROR;
end;
``` -/
def decodeShift (shift : BitVec 2) : ShiftType :=
  if shift = 0b00#2 then .lsl
  else if shift = 0b01#2 then .lsr
  else if shift = 0b10#2 then .asr
  else .ror

/-- Decode a word of the add/subtract (shifted register) class: ADD, ADDS, SUB, SUBS.

Fields from the diagram (`adds_addsub_shift.xml:48-83`, the same on the other three pages):
`sf[31] op[30] S[29] 01011[28:24] shift[23:22] 0[21] Rm[20:16] imm6[15:10] Rn[9:5] Rd[4:0]`.
The class bits are checked by `decode`, not here.

Decode section (identical on `add_addsub_shift.xml:99-107`, `adds_addsub_shift.xml:112-120`,
`sub_addsub_shift.xml:111-119`, `subs_addsub_shift.xml:116-124`):

```
if shift == '11' then EndOfDecode(Decode_UNDEF); end;
if sf == '0' && imm6[5] == '1' then EndOfDecode(Decode_UNDEF); end;
let d : integer{} = UInt(Rd);
let n : integer{} = UInt(Rn);
let m : integer{} = UInt(Rm);
let datasize : integer{} = 32 << UInt(sf);
let shift_type : ShiftType = DecodeShift(shift);
let shift_amount : integer = UInt(imm6);
```

Both UNDEFINED cases give `none`. `op` selects ADD or SUB and `S` sets the flags (class
`addsub_shift`, `encodingindex.xml:90094-90210`, rows `ADD_32_addsub_shift` to
`SUBS_64_addsub_shift`). -/
def decodeAddSubShifted (word : BitVec 32) : Option Instr :=
  let sf := word.extractLsb' 31 1
  let op := word.extractLsb' 30 1
  let s := word.extractLsb' 29 1
  let shift := word.extractLsb' 22 2
  let rm := word.extractLsb' 16 5
  let imm6 := word.extractLsb' 10 6
  let rn := word.extractLsb' 5 5
  let rd := word.extractLsb' 0 5
  if shift = 0b11#2 then none
  else if sf = 0#1 ∧ imm6.getLsbD 5 = true then none
  else some (.addSubShifted (Width.ofSf sf) (AddSubOp.ofOp op) (s == 1#1) rd rn rm
    (decodeShift shift) imm6)

/-- Decode a word of the conditional select class: CSEL and CSINV.

Fields from the class diagram (class `condsel`, `encodingindex.xml:90599-90636`):
`sf[31] op[30] S[29] 11010100[28:21] Rm[20:16] cond[15:12] op2[11:10] Rn[9:5] Rd[4:0]`.
The class bits are checked by `decode`, not here.

Class table (`encodingindex.xml:90658-90735`): `S = 1` is UNALLOCATED
(`UNALLOCATED_918_condsel`, `90665`), `S = 0` with `op2 = 1x` is UNALLOCATED
(`UNALLOCATED_919_condsel`, `90658`); with `S = 0`, `(op, op2) = (0, 00)` is CSEL,
`(0, 01)` CSINC, `(1, 00)` CSINV, `(1, 01)` CSNEG. Only the CSEL and CSINV rows are
decoded (`CSEL_32_condsel`, `CSEL_64_condsel`, `CSINV_32_condsel`, `CSINV_64_condsel`);
every other word of the class gives `none` (CSINC and CSNEG are not modelled).

Decode section (`csel.xml:99-103`, `csinv.xml:115-119`), with no UNDEFINED case:

```
let d : integer{} = UInt(Rd);
let n : integer{} = UInt(Rn);
let m : integer{} = UInt(Rm);
let datasize : integer{} = 32 << UInt(sf);
let condition : bits(4) = cond;
``` -/
def decodeCondSelect (word : BitVec 32) : Option Instr :=
  let sf := word.extractLsb' 31 1
  let op := word.extractLsb' 30 1
  let s := word.extractLsb' 29 1
  let rm := word.extractLsb' 16 5
  let cond := word.extractLsb' 12 4
  let op2 := word.extractLsb' 10 2
  let rn := word.extractLsb' 5 5
  let rd := word.extractLsb' 0 5
  if s = 0#1 ∧ op = 0#1 ∧ op2 = 0b00#2 then
    some (.condSelect (Width.ofSf sf) .csel rd rn rm cond)
  else if s = 0#1 ∧ op = 1#1 ∧ op2 = 0b00#2 then
    some (.condSelect (Width.ofSf sf) .csinv rd rn rm cond)
  else none

/-- Decode a word of the unconditional branch (register) class: RET only.

Fields from the class diagram (class `branch_reg`, `encodingindex.xml:77622-77649`,
Arm ARM p. C4-817):
`1101011[31:25] opc[24:21] op2[20:16] op3[15:10] Rn[9:5] op4[4:0]`.
The class bits are checked by `decode`, not here.

RET row (`RET_64R_branch_reg`, `encodingindex.xml:77781`; `ret.xml:26-79`):
`opc = 0010`, `op2 = 11111`, `op3 = 000000`, `op4 = 00000`. Decode section (`ret.xml:90`):
`n = UInt(Rn)`.

Every other word of the class gives `none`. BR (`opc = 0000`), BLR, the
pointer-authentication returns (`opc = 0010`, `op3 = 00001x`: RETAA, RETAB, RETAASPPCR,
RETABSPPCR) and the rest are not modelled. Among the UNALLOCATED rows are
`opc = 00x0`, `op2 = 11111`, `op3 = 000000`, `op4 ≠ 00000` (`UNALLOCATED_814_branch_reg`,
`encodingindex.xml:77689`) and `op2 ≠ 11111` (`UNALLOCATED_802_branch_reg`, `77681`). -/
def decodeRet (word : BitVec 32) : Option Instr :=
  let opc := word.extractLsb' 21 4
  let op2 := word.extractLsb' 16 5
  let op3 := word.extractLsb' 10 6
  let rn := word.extractLsb' 5 5
  let op4 := word.extractLsb' 0 5
  if opc = 0b0010#4 ∧ op2 = 0b11111#5 ∧ op3 = 0b000000#6 ∧ op4 = 0b00000#5 then
    some (.ret rn)
  else none

/-- Decode a 32-bit A64 word of the modelled slice; `none` for every other word (reserved
or not modelled, see the module docstring).

The class is chosen from the A64 encoding index (Arm ARM C4.1):

* `[28:24] = 01011`, `[21] = 0`: add/subtract (shifted register). Top level
  `op1 [28:25] = x101` is Data Processing – Register (p. C4-558); in that group
  `op1 [28] = 0`, `op2 [24:21] = 1xx0` (p. C4-821).
* `[28:21] = 11010100`: conditional select. Data Processing – Register with
  `op1 [28] = 1`, `op2 [24:21] = 0100` (p. C4-821).
* `[31:25] = 1101011`: unconditional branch (register). Branches group
  `op0 [31:29] = 110` with `op1 [25:12] = 1x…x` (p. C4-810); class diagram p. C4-817.

The three class patterns differ in bits 28:25 (`0101`, `1101`, `1011`), so at most one
holds and their order does not matter. -/
def decode (word : BitVec 32) : Option Instr :=
  if word.extractLsb' 24 5 = 0b01011#5 ∧ word.extractLsb' 21 1 = 0#1 then
    decodeAddSubShifted word
  else if word.extractLsb' 21 8 = 0b11010100#8 then
    decodeCondSelect word
  else if word.extractLsb' 25 7 = 0b1101011#7 then
    decodeRet word
  else none

end Silmaril.Machine.AArch64
