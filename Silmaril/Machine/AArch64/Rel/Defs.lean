module

public import Silmaril.Machine.AArch64.Step.Defs

/-!
# AArch64 written as rules: `ExecRel` for one instruction, `Step` for a whole step

Two relations, written as rules from the Arm text.

`ExecRel instr m o` means: executing the decoded instruction `instr` in the machine state
`m` ends with the outcome `o`. It is a second description of what one decoded instruction
does, written as rules from the Arm instruction pages. The first description is the
function `Instr.exec` of `Silmaril.Machine.AArch64.Step.Defs` (the runner).

`Step m o` means: one whole step of the machine in the state `m` ends with the outcome `o`.
A whole step is the fetch, the decoding, the guard at the last instruction address, the
guard for a load or a store through a misaligned stack pointer, and the execution of the
decoded instruction. It is a second description of `MState.step` of the same module, which is the
runner for a whole step.

Neither relation is defined by calling the runner. How far the descriptions are independent
of each other is said under "What is shared with the runner, and what is not" for `ExecRel`
and under "A whole step: `Step`" for `Step`.

`ExecRel` has one rule for each Arm page and for each way the page can go, 38 rules in
all:

* `ret`: RET.
* `add`, `adds`, `sub`, `subs`: ADD, ADDS, SUB and SUBS (shifted register).
* `cselHolds`, `cselElse`: CSEL when the condition holds, and when it does not.
* `csinvHolds`, `csinvElse`: CSINV, in the same two ways.
* `orr`: ORR (shifted register).
* `bCondTaken`, `bCondNotTaken`: B.cond when the condition holds and the branch is taken,
  and when it does not hold.
* `cbzTaken`, `cbzNotTaken`: CBZ when the register is zero and the branch is taken, and
  when it is not zero.
* `cbnzTaken`, `cbnzNotTaken`: CBNZ when the register is not zero and the branch is taken,
  and when it is zero.
* `movz`: MOVZ.
* `nop`: NOP.
* `ldrbOffset`, `ldrbOffsetFault`: LDRB with an unsigned offset when the byte is loaded,
  and when the load fails.
* `ldrbPre`, `ldrbPreFault`: LDRB with pre-index, in the same two ways.
* `ldrbPost`, `ldrbPostFault`: LDRB with post-index, in the same two ways.
* `brk`: BRK.
* `addImm`: ADD (immediate).
* `ldrOffset`, `ldrOffsetFault`, `ldrPre`, `ldrPreFault`, `ldrPost`, `ldrPostFault`: LDR
  (immediate) in its three forms, each when the four or eight bytes are loaded, and when
  the load fails. The data size is a parameter of each rule.
* `strOffset`, `strOffsetFault`, `strPre`, `strPreFault`, `strPost`, `strPostFault`: STR
  (immediate) in its three forms, each when the bytes are stored, and when the store fails.

All rules of `ExecRel` but the nine `…Fault` rules and `brk` end in `retired`. The nine
`…Fault` rules end in `dataFault` and `brk` ends in `trapped`; these two outcomes have no
state. Three rules change the memory: `strOffset`, `strPre` and `strPost`. No other rule
does.

`Step` has five more rules, one for each way a step can end:

* `fetchFails`: no word could be fetched at the PC.
* `decodeRejects`: the fetched word is not decoded by the model.
* `lastAddress`: the PC is the last instruction address.
* `spMisaligned`: the decoded instruction is a load or a store with the stack pointer as
  its base, and the stack pointer is not a multiple of 16.
* `executes`: the decoded instruction is executed by a rule of `ExecRel`.

## Sources

Arm A64 ISA XML 2026-09 and Arm ARM DDI 0487 M.d. A rule of `ExecRel` is the Operation
section of its page, and then the PC. The quotations leave out the blank lines of the
pages. This section and the next five are about `ExecRel`; the sources of `Step` are in
the section "A whole step: `Step`".

The rules are stated for every `Instr`, also for the kinds that `decode` never gives
because a Decode section makes them UNDEFINED: an add or subtract with the shift ROR, and a
32-bit add, subtract or ORR with a shift amount of 32 or more
(`adds_addsub_shift.xml:112-113`, `orr_log_shift.xml:115`;
`decode_addSubShifted_wellFormed` and `decode_logicalShifted_wellFormed` in
`Silmaril.Machine.AArch64.Decode.Thms`). For those the rules follow the same lines of the
Operation section; Arm defines no behaviour for them. ORR with the shift ROR is not such a
kind: it is defined, and `decode` gives it. Three more kinds that `decode` never gives:

* a 32-bit MOVZ with `hw` of 2 or more, UNDEFINED in the Decode section (`movz.xml:97`;
  `decode_moveWide_wellFormed`). The rule `movz` gives the product `imm16 × 2^(16 × hw)`
  modulo `2^32`, which is 0.
* an LDRB with pre-index or post-index whose base register is also its target and is not
  register 31, CONSTRAINED UNPREDICTABLE (`ldrb_imm.xml:290-299`; Arm ARM K1.2.17.11.1,
  p. K1-16824, which lists four behaviours of which one must occur;
  `decode_loadStoreImm_wellFormed`). The rules `ldrbPre` and `ldrbPost` follow the
  Operation section with `wb_unknown` false: the target is written first and the base
  second, so the register ends with the written-back address. The XML's own
  `ConstrainUnpredictable` returns `Constraint_WBSUPPRESS` for this case
  (`shared_pseudocode.xml:46549-46550`), one IMPLEMENTATION DEFINED choice; the rules do
  not follow it, and `decode` gives `none` for such a word.
* an LDR or STR with pre-index or post-index whose base register is also its `Rt` and is
  not register 31, CONSTRAINED UNPREDICTABLE (`ldr_imm_gen.xml:365-374`,
  `str_imm_gen.xml:358-367`; Arm ARM K1.2.17.10.1, p. K1-16824, for the load and
  K1.2.17.24.1, p. K1-16829, for the store, where the permitted behaviours are others:
  among them "the value stored is UNKNOWN"; `decode_loadStoreImm_wellFormed`). The rules
  `ldrPre` and `ldrPost` follow the Operation section with `wb_unknown` false, as those of
  LDRB do. The rules `strPre` and `strPost` follow it with `rt_unknown` false: the value
  stored is that of the register before the writeback, which is what the XML's
  `ConstrainUnpredictable` returns for a store (`shared_pseudocode.xml:46551-46552`).
  `decode` gives `none` for such a word.

**ADDS (shifted register)**, `adds_addsub_shift.xml:227-236` (Arm ARM C6.2.11):

```
let operand1 : bits(datasize) = X{datasize}(n);
let operand2 : bits(datasize) = ShiftReg{datasize}(m, shift_type, shift_amount);
var result : bits(datasize);
var nzcv : bits(4);
(result, nzcv) = AddWithCarry{datasize}(operand1, operand2, '0');
X{datasize}(d) = result;
PSTATE.[N,Z,C,V] = nzcv;
```

**ADD**, `add_addsub_shift.xml:213-219` (C6.2.6): the same with
`(result, -) = AddWithCarry{datasize}(operand1, operand2, '0');` and no flag write.
**SUBS**, `subs_addsub_shift.xml:231-240` (C6.2.465): as ADDS with
`let operand2 : bits(datasize) = NOT ShiftReg{datasize}(m, shift_type, shift_amount);` and
carry-in `'1'`. **SUB**, `sub_addsub_shift.xml:226-232` (C6.2.458): as SUBS with
`(result, -)` and no flag write.

**CSINV**, `csinv.xml:258-265` (C6.2.142):

```
var result : bits(datasize);
if ConditionHolds(condition) then
    result = X{datasize}(n);
else
    result = NOT X{datasize}(m);
end;
X{datasize}(d) = result;
```

**CSEL**, `csel.xml:241-248` (C6.2.138): the same with `result = X{datasize}(m);` in the
else branch.

**ORR (shifted register)**, `orr_log_shift.xml:229-233` (C6.2.302):

```
let operand1 : bits(datasize) = X{datasize}(n);
let operand2 : bits(datasize) = ShiftReg{datasize}(m, shift_type, shift_amount);
let result : bits(datasize) = operand1 OR operand2;
X{datasize}(d) = result;
```

**B.cond**, `b_cond.xml:167-172` (C6.2.34):

```
let branch_conditional : boolean = TRUE;
if ConditionHolds(condition) then
    BranchTo{64}(PC64() + offset, BranchType_DIR, branch_conditional);
else
    BranchNotTaken(BranchType_DIR, branch_conditional);
end;
```

Its Decode section (`b_cond.xml:68-69`) has
`let offset : bits(64) = SignExtend{}(imm19::'00');` and
`let condition : bits(4) = cond;`. The page says the same about the offset in words, at the
label of the assembler syntax (`b_cond.xml:160`; Arm ARM p. C6-1862): "encoded as "imm19"
times 4", an offset "from the address of this instruction". The rules follow the sentence;
see "B.cond: the target, and what is left out".

**RET**, `ret.xml:106-116` (C6.2.338):

```
var target : bits(64) = X{}(n);
if IsFeatureImplemented(FEAT_GCS) && GCSPCREnabled(PSTATE.EL) then
    target = LoadCheckGCSRecord(target, GCSInstType_PRET);
    SetCurrentGCSPointer(GetCurrentGCSPointer() + 8);
end;
// Value in BTypeNext will be used to set PSTATE.BTYPE
BTypeNext = '00';
let branch_conditional : boolean = FALSE;
BranchTo{64}(target, BranchType_RET, branch_conditional);
```

**CBZ**, `cbz.xml:119-125` (C6.2.78, p. C6-1943):

```
let branch_conditional : boolean = TRUE;
let operand1 : bits(datasize) = X{datasize}(t);
if IsZero(operand1) then
    BranchTo{64}(PC64() + offset, BranchType_DIR, branch_conditional);
else
    BranchNotTaken(BranchType_DIR, branch_conditional);
end;
```

**CBNZ**, `cbnz.xml:119-125` (C6.2.77, p. C6-1942): the same with
`if !IsZero(operand1) then`. The Decode section of both (`cbz.xml:85-87`,
`cbnz.xml:85-87`) has `let datasize : integer{} = 32 << UInt(sf);` and
`let offset : bits(64) = SignExtend{}(imm19::'00');`. Both pages say about the label
(`cbz.xml:104`, `cbnz.xml:104`): "Its offset from the address of this instruction, in the
range" of 1MB to either side, "is encoded as "imm19" times 4." And: "This instruction does
not affect condition flags." (`cbz.xml:19`.)

**MOVZ**, `movz.xml:151-155` (C6.2.285, p. C6-2454):

```
var result : bits(datasize) = Zeros{};
result[pos+15:pos] = imm;
X{datasize}(d) = result;
```

Its Decode section (`movz.xml:97-102`; p. C6-2453) has `let imm : bits(16) = imm16;` and
`let pos : integer{} = UInt(hw) << 4;`. The page says the same in whole numbers, at the
operands of the assembler syntax (`movz.xml:119`, `:135`; p. C6-2453): "the 16-bit unsigned
immediate, in the range 0 to 65535", and "the amount by which to shift the immediate left,
either 0 (the default), 16, 32, or 48, encoded in the "hw" field as <shift>/16". The rule
follows the sentences.

**NOP**, `nop.xml:95` (C6.2.299, p. C6-2483): `return; // Do nothing`. "This instruction
does nothing, other than advance the value of the program counter by 4." (`nop.xml:13-14`.)

**LDRB (immediate)**, `ldrb_imm.xml:303-334` (C6.2.220, pp. C6-2314 to C6-2315), without
the lines `305-307`, which build the access descriptor:

```
var address : bits(64);
if n == 31 then
    CheckSPAlignment();
    address = SP{64}();
else
    address = X{64}(n);
end;
if !postindex then
    address = AddressAdd(address, offset, accdesc);
end;
let data : bits(8) = Mem{8}(address, accdesc);
X{32}(t) = ZeroExtend{32}(data);
if wback then
    if wb_unknown then
        address = ARBITRARY : bits(64);
    elsif postindex then
        address = AddressAdd(address, offset, accdesc);
    end;
    if n == 31 then
        SP{64}() = address;
    else
        X{64}(n) = address;
    end;
end;
```

The Decode section of each form sets three values (`ldrb_imm.xml:241-243`, `:178-180`,
`:108-110`; p. C6-2314 for the first, p. C6-2313 for the other two): for the unsigned
offset `wback = FALSE`, `postindex = FALSE` and `offset = LSL(ZeroExtend{64}(imm12), 0)`;
for pre-index `wback = TRUE`, `postindex = FALSE` and `offset = SignExtend{}(imm9)`; for
post-index `wback = TRUE`, `postindex = TRUE` and the same offset. The page says the same
about the offsets in words (`ldrb_imm.xml:276`, `:268`; p. C6-2314): "the optional positive
immediate byte offset, in the range 0 to 4095", and "the signed immediate byte offset, in
the range -256 to 255". The rules follow the sentences; see "LDRB: the address, the order,
and what is left out".

**BRK**, `brk.xml:95` (C6.2.49, p. C6-1887): `AArch64_SoftwareBreakpoint(comment);`. Its
Decode section (`brk.xml:76-79`) has `let comment : bits(16) = imm16;` and, under
`if IsFeatureImplemented(FEAT_BTI)`, `SetBTypeCompatible(TRUE);`. The page says in words:
"This instruction generates a Breakpoint Instruction exception. The PE records the
exception in ESR_ELx, using the EC value 0x3C, and captures the value of the immediate
argument in ESR_ELx.ISS." (`brk.xml:13-17`.) See "BRK: what is kept".

**ADD (immediate)**, `add_addsub_imm.xml:188-198` (C6.2.5, p. C6-1814):

```
let operand1 : bits(datasize) = if n == 31 then SP{datasize}() else X{datasize}(n);
let operand2 : bits(datasize) = ZeroExtend{}(imm);
var result : bits(datasize);
(result, -) = AddWithCarry{datasize}(operand1, operand2, '0');
if d == 31 then
    SP{64}() = ZeroExtend{64}(result);
else
    X{datasize}(d) = result;
end;
```

Its Decode section (`add_addsub_imm.xml:109-113`; p. C6-1813) has
`let datasize : integer{} = 32 << UInt(sf);` and
`let imm : bits(24) = if sh == '0' then Zeros{12}::imm12 else imm12::Zeros{12};`. The page
says the same about the immediate in whole numbers, at the operands of the assembler syntax
(`add_addsub_imm.xml:138`, `:143-161`; p. C6-1813): `<imm>` "Is an unsigned immediate, in
the range 0 to 4095, encoded in the "imm12" field.", and `<shift>` is `LSL #0` for `sh = 0`
and `LSL #12` for `sh = 1`. The rule follows the sentences; see "ADD (immediate): register
31 and the immediate".

**LDR (immediate)**, `ldr_imm_gen.xml:378-409` (C6.2.216, p. C6-2305), without the lines
`380-382`, which build the access descriptor:

```
var address : bits(64);
if n == 31 then
    CheckSPAlignment();
    address = SP{64}();
else
    address = X{64}(n);
end;
if !postindex then
    address = AddressAdd(address, offset, accdesc);
end;
let data : bits(datasize) = Mem{datasize}(address, accdesc);
X{regsize}(t) = ZeroExtend{regsize}(data);
if wback then
    if wb_unknown then
        address = ARBITRARY : bits(64);
    elsif postindex then
        address = AddressAdd(address, offset, accdesc);
    end;
    if n == 31 then
        SP{64}() = address;
    else
        X{64}(n) = address;
    end;
end;
```

The Decode section of each form sets `wback` and `postindex` as for LDRB, and
(`ldr_imm_gen.xml:297-300`, `:215-218`, `:126-129`; p. C6-2304 for the unsigned offset and
for pre-index, p. C6-2303 for post-index) `let scale : integer{} = UInt(size);` with
`let offset : bits(64) = LSL(ZeroExtend{64}(imm12), scale);` for the unsigned offset and
`let offset : bits(64) = SignExtend{}(imm9);` for pre-index and post-index. The shared
Decode section (`ldr_imm_gen.xml:356-374`) has `let datasize : integer{} = 8 << scale;` and
`let regsize : integer{} = if datasize == 64 then 64 else 32;`. The page says the same
about the offsets in words (`ldr_imm_gen.xml:341`, `:349`, `:325`): the unsigned offset is
"a multiple of 4 in the range 0 to 16380, defaulting to 0 and encoded in the "imm12" field
as <pimm>/4" at 32 bits and "a multiple of 8 in the range 0 to 32760, defaulting to 0 and
encoded in the "imm12" field as <pimm>/8" at 64 bits, and the other is "the signed
immediate byte offset, in the range -256 to 255, encoded in the "imm9" field". The rules
follow the sentences; see "LDR and STR".

**STR (immediate)**, `str_imm_gen.xml:371-406` (C6.2.415, p. C6-2730), without the lines
`373-375`, which build the access descriptor:

```
var address : bits(64);
if n == 31 then
    CheckSPAlignment();
    address = SP{64}();
else
    address = X{64}(n);
end;
if !postindex then
    address = AddressAdd(address, offset, accdesc);
end;
var data : bits(datasize);
if rt_unknown then
    data = ARBITRARY : bits(datasize);
else
    data = X{datasize}(t);
end;
Mem{datasize}(address, accdesc) = data;
if wback then
    if postindex then
        address = AddressAdd(address, offset, accdesc);
    end;
    if n == 31 then
        SP{64}() = address;
    else
        X{64}(n) = address;
    end;
end;
```

Its Decode sections set the same values as those of LDR (`str_imm_gen.xml:291-294`,
`:209-212`, `:120-123`; pp. C6-2728 to C6-2729; and `:350-367` with
`let datasize : integer{} = 8 << scale;`).

The functions these pages call, all in `shared_pseudocode.xml`:

* `X{}`, `20846-20868`: the register accessor. Register 31 is the zero register: the
  getter has `return Zeros{rw};` for it, and the setter writes
  `_R[[n]] = ZeroExtend{64}(value);` only `if n != 31`. So a 32-bit write clears bits 63:32
  (Arm ARM C1.2.6.1, p. C1-351). Here: `State.readX`, `State.writeX`.
* `ShiftReg`, `20910-20920`: the second operand, shifted. Here: `shiftReg`.
* `AddWithCarry`, `41060-41070`: the sum and the four flags. Here: `Spec.addWithCarry`.
* `ConditionHolds`, `43924-43946`: the condition test. Here: `Spec.condHolds`, which is the
  table of Arm ARM C1.2.4 (see the next section).
* `BranchTo`, `43544-43568`, and `AArch64_BranchAddr`, `41108-41119`: the PC of a RET and
  of a B.cond, CBZ or CBNZ that is taken (see "RET: what is left out", "B.cond: the target,
  and what is left out" and "CBZ and CBNZ").
* `PC64`, `20802-20805`: `return _PC;`, the address of the B.cond, CBZ or CBNZ itself.
  Here: `m.core.pc`.
* `BranchNotTaken`, `47674-47681`: called by a B.cond, CBZ or CBNZ that is not taken. It
  changes no state of the model.
* `SP{}`: the stack pointer, for the base of an LDRB, LDR or STR whose `n` is 31, and for
  the source and the destination of ADD (immediate) when their number is 31. Here:
  `State.readXSP`, `State.writeXSP`, which choose between it and `X{}` by the register
  number (`ldrb_imm.xml:309-314`, `:329-333`; `ldr_imm_gen.xml:384-389`, `:404-408`;
  `str_imm_gen.xml:377-382`, `:401-405`; `add_addsub_imm.xml:188`, `:194-198`).
* `AddressAdd`, `43839-43844`: the address of a load or a store, `base + offset` on 64
  bits, then `PointerAddCheckAtEL`, which changes nothing without FEAT_CPA2
  (`EffectiveCPTA`, `13979-13983`). Here: `+` on 64-bit vectors.
* `Mem{8}`, `16651` and following: the read of one byte, with read permission. Here:
  `loadByte`.
* `Mem{datasize}` for LDR and STR, the same accessor: a read or a write of
  `let bytes : integer{} = size DIV 8;` bytes (`16659`), four or eight, in little-endian
  order: for an aligned address one access with `AArch64_MemSingle`, whose comment is
  "Perform an atomic, little-endian read of 'size' bits." (`16106`), and byte by byte
  `value[7:0]` at the address and `value[i*:8]` at the address plus `i` (`16738-16751` for
  a read, `16844-16859` for a write; Arm ARM B2.9.1 with Figure B2-2, pp. B2-315 to
  B2-316). Here: `load` and `store` of `Silmaril.Machine.AArch64.Memory.Defs`. Its
  alignment check (`16663-16674`, `16769-16779`) faults only if
  `AArch64_UnalignedAccessFaults`; the model assumes `SCTLR_EL1.A = 0`, and no rule has an
  alignment premise (section "LDR and STR").
* `CheckSPAlignment`, `16622-16637`: no rule of `ExecRel` has it. It is the rule
  `spMisaligned` of `Step` (section "A whole step: `Step`").
* `AArch64_SoftwareBreakpoint`, `11896-11915`: the exception entry of BRK. The rule `brk`
  keeps its argument and nothing else (section "BRK: what is kept").

## What is shared with the runner, and what is not

**Shared: one version, so a mistake is in both descriptions.** `loadByte`, `load`,
`store`, `State.readX`, `State.readXSP`, `State.writeX`, `State.writeXSP`, `State.setPC`,
`State.setNZCV`, `shiftReg` and the `OR` of ORR (it is `|||` on bit vectors in the rule
`orr` and in the runner, so nothing in the rule `orr` has a second version). `Step` shares
four more pieces with the runner: `fetch`, `decode`, `lastInstrAddress` and
`Instr.checksSPAlignment` (section "A whole step: `Step`").

**Described a second time: the rule differs from the runner, and a theorem proves the two
equal.**

| Piece | In the rules | In the runner | Proved equal by |
|---|---|---|---|
| flags | `Spec.addWithCarry` | `addWithCarry` | `addWithCarry_eq_spec_of_pos` |
| conditions | `Spec.condHolds` | `condHolds` | `condHolds_eq_spec` |
| branch offset | `imm19 × 4` | `SignExtend(imm19:'00')` | `branchOffset_eq_spec` |
| zero test of CBZ, CBNZ | `.toNat = 0` | `== 0` | `isZero_iff` |
| MOVZ value | `imm16 × 2^(16 × hw)` | shift | `moveWideValue_eq_spec` |
| ADD immediate | `imm12`, `× 4096` with `LSL #12` | concatenation, `ZeroExtend` | (2) |
| LDR, STR unsigned offset | `(w.bits / 8) × imm12` | shift by `scale` | (3) |
| LDR, STR byte count | `w.bits / 8` | 4 or 8, by cases on `w` | (4) |
| LDR, STR value | `ofNat … value.toNat` | the vector itself | (4) |
| LDRB offsets | `ofNat imm12.toNat`, `ofInt imm9.toInt` | `setWidth`, `signExtend` | (1) |
| the loaded byte, extended | `ofNat 32 byte.toNat` | `setWidth 32` | `zeroExtend_byte_eq` |
| SP test (in `Step`) | `mod 16` | bits 3:0 | `spAligned_iff` |

(1) is `IndexMode.offset_eq_spec`, (2) is `addSubImmValue_eq_spec`, (3) is
`ldr_offset_eq_spec` and `str_offset_eq_spec`, and (4) is `loadWidth_eq` and
`storeWidth_eq`. The theorems are in `Silmaril.Machine.AArch64.Flags.Thms` (the first two)
and `Silmaril.Machine.AArch64.Step.Thms`.

The rows are not of the same weight. The flags, the conditions, the branch offset, the
MOVZ value, the ADD immediate and the unsigned offset of LDR and STR are computed in a
second way, by another formula. The other bridges, for the zero test, the LDRB offsets,
the extended byte, the byte count and the value of LDR and STR, and the SP test, are
identities between two ways of writing the same thing; they are evidence against no
arithmetic mistake.

* The rules use `Spec.addWithCarry`. It is Arm's `AddWithCarry` over whole numbers
  (`shared_pseudocode.xml:41060-41070`), with N and Z stated by their meaning in Arm ARM
  B1.3; see `Silmaril.Machine.AArch64.Flags.Defs`. The runner uses `addWithCarry`, which
  computes the flags with bit formulas.
* The rules use `Spec.condHolds`. It is the table of condition codes, Arm ARM C1.2.4,
  Table C1-1, p. C1-350. The instruction pages call `ConditionHolds`
  (`shared_pseudocode.xml:43924-43946`), and the runner uses `condHolds`, which follows
  that pseudocode. So for a condition the rules follow the table, not the function the page
  names.
* The rules `bCondTaken`, `cbzTaken` and `cbnzTaken` use `Spec.branchOffset`: `imm19`, read
  as a signed number, times 4, as a whole number. It is the page's sentence "encoded as
  "imm19" times 4" (`b_cond.xml:160`, `cbz.xml:104`, `cbnz.xml:104`). The runner uses
  `branchOffset`, which follows the Decode line `SignExtend{}(imm19::'00')`
  (`b_cond.xml:68`, `cbz.xml:87`, `cbnz.xml:87`) with bits. So for the offset the rules
  follow the sentence, not the pseudocode. Only the value of the offset has a second
  version. The address it is added to, `m.core.pc`, and the 64-bit addition are the same in
  the rules and in the runner; `blt_taken_rejects_next_base` of
  `Silmaril.Machine.AArch64.Rel.Examples.Thms` is the example about that address.
* The four rules for CBZ and CBNZ state the zero test on the number: the register value,
  as a natural number, is 0 or is not. The runner compares the vector with the zero vector.
* The rule `movz` uses `Spec.moveWideValue`: the number `imm16` times `2^(16 × hw)`, from
  the page's sentences about the immediate and the shift (`movz.xml:119`, `:127`, `:135`).
  The runner uses `moveWideValue`, which follows the Operation lines with a shift of bits.
* The six rules for LDRB state the offset as a number: `imm12` as a natural number, and
  `imm9` as a signed number (`ldrb_imm.xml:276`, `:268`). The runner uses
  `IndexMode.offset`, which follows the Decode lines with `ZeroExtend` and `SignExtend`.
  The three rules that load state the byte written to the target as the 32-bit vector of
  the byte as a number; the runner zero-extends the vector.
* The twelve rules for LDR and STR state the unsigned offset as a product: the number of
  bytes of the access, `w.bits / 8`, times `imm12`, from the pages' sentences about
  `<pimm>` (`ldr_imm_gen.xml:341`, `:349`). The runner shifts `imm12` left by
  `LoadStoreOp.scale`, as the Decode line does. They state the number of bytes as
  `w.bits / 8`, Arm's `bytes = size DIV 8` (`shared_pseudocode.xml:16659`); the runner
  picks 4 or 8 by cases on the width (`loadWidth`, `storeWidth`). And they carry the value
  that is loaded or stored through its number, `BitVec.ofNat … value.toNat`, where the
  runner passes the vector; no rule has a cast. The address apart from the offset, the
  registers, the order of the access and the writeback, and `load` and `store` themselves
  have one version.
* The rule `addImm` uses `Spec.addWithCarry` for the sum, as the rules for add and
  subtract (shifted register) do, and `Spec.addSubImmValue` for the immediate: the number
  `imm12`, times 4096 with `LSL #12`, from the page's sentences about `<imm>` and `<shift>`
  (`add_addsub_imm.xml:138`, `:143-161`). The runner uses `addWithCarry` and
  `addSubImmValue`, which follows the Decode line `Zeros{12}::imm12` or `imm12::Zeros{12}`
  and the `ZeroExtend` of the Operation section with bits. Which register number means the
  stack pointer has one version: `State.readXSP` and `State.writeXSP` in both.
* The rule `brk` has no second version of anything: it is the outcome `trapped imm16`, as
  in the runner.
* The rules `spMisaligned` and `executes` of `Step` state the alignment of the stack
  pointer as "a multiple of 16"; the runner tests bits 3:0.

**How independent the two descriptions are.** Less than two separately written texts. The
outcome of each rule is the same expression as the equation for the runner in
`Silmaril.Machine.AArch64.Step.Thms` (`Instr.exec_ret`, `Instr.exec_add` and the others),
with the pieces of the table exchanged: `Spec.addWithCarry` in the place of `addWithCarry`;
the select rules are the two branches of `Instr.exec_csel` and `Instr.exec_csinv`; the two
B.cond rules are the two branches of `Instr.exec_bCond`, with `Spec.branchOffset` in the
place of `branchOffset`; the four rules for CBZ and CBNZ are the two branches of
`Instr.exec_cbz` and of `Instr.exec_cbnz`; the six rules for LDRB are the two branches of
`Instr.exec_ldrb_offset`, `Instr.exec_ldrb_pre` and `Instr.exec_ldrb_post`; the twelve
rules for LDR and STR are the two branches of `Instr.exec_ldr_offset`, `Instr.exec_ldr_pre`,
`Instr.exec_ldr_post`, `Instr.exec_str_offset`, `Instr.exec_str_pre` and
`Instr.exec_str_post`, with the three pieces of the table exchanged; the rule `addImm` is
`Instr.exec_addImm` with `Spec.addWithCarry` and `Spec.addSubImmValue` in the places of
`addWithCarry` and `addSubImmValue`; the rule `orr` is `Instr.exec_orr` unchanged, the
rule `nop` is `Instr.exec_nop` unchanged, and the rule `brk` is `Instr.exec_brk`
unchanged. Both were written from the same Arm lines. A reading mistake made the same way
in both, such as swapped operands, a writeback before the register write, the offset added
for post-index, or register 31 read as the zero register where the page has the stack
pointer, would be in both and the agreement theorem would not show it. The worked examples
of `Silmaril.Machine.AArch64.Rel.Examples.Thms`, with values computed by hand, are the
evidence against such a mistake.

## Agreement with the runner

`ExecRel.iff_exec` in `Silmaril.Machine.AArch64.Rel.Thms`: `ExecRel instr m o` holds
exactly when `Instr.exec instr m` is `o`.

The agreement theorem adds no new arithmetic evidence beyond the bridge theorems of the
table above. It shows that the rules and the runner put the pieces together in the same
way: which registers are read, whether the second operand is inverted, what the carry-in
is, whether the flags are written, which branch a select takes, whether a conditional
branch is taken, and what the PC becomes. For ORR, for NOP and for BRK it shows no more
than that the rule and the runner are the same expression; for these three the worked
examples are the evidence. For CBZ, CBNZ, MOVZ, LDRB, LDR, STR and ADD (immediate) it shows
in addition:

* CBZ and CBNZ: that the rules and the runner read the same register at the same data
  size, take the branch on the same test (zero for CBZ, not zero for CBNZ), and give the
  same two PCs.
* MOVZ: that they write the same register at the same data size with the same value
  (`moveWideValue_eq_spec`).
* LDRB: that they pick the same address for each form (the base, or the base plus the
  offset), the same extension of the byte, the same target and the same writeback (none,
  or the base plus the offset into the base register), and the same order of the register
  write and the writeback. They also agree that a failed read gives `dataFault`. But the
  order "read before write" has one description only: a fault has no state, in the rules
  and in the runner alike, so neither could show a register written before a failed read.
  That order is not observable in the model, and no example can show it: every order gives
  the same `dataFault`. The description of it is shared between the rules and the runner.
* LDR: as LDRB, with the same number of bytes read (4 or 8) and the same scaled offset
  (`ldr_offset_eq_spec`), and the same register write at the data size. As for LDRB, the
  order "read before write" is not observable in the model.
* STR: that they pick the same address for each form, store the same number of bytes of
  the same register value, give the same memory, and write back the same base. They also
  agree that a failed store gives `dataFault`. The order "write to memory before the
  writeback" is not observable either, for the same reason: a fault has no state. That the
  stored register is read with 31 as the zero register is in the shared `State.readX`; the
  worked examples are the evidence for that.
* ADD (immediate): that they read the same source and write the same destination at the
  same data size, add with carry-in 0, write no flag, and use the same immediate
  (`addSubImmValue_eq_spec`). That register 31 is the stack pointer in both places has one
  description only (`State.readXSP`, `State.writeXSP`); the worked examples are the
  evidence for it.

Agreement does **not** show:

* **The decoder.** Both sides take a decoded `Instr`. Whether a word decodes to the right
  `Instr` is no part of it.
* **Anything about hardware.** Both sides are written by hand from the Arm text.

## The PC

The Operation sections of the thirteen pages that retire without a branch do not mention
the PC: the seven of ADD, ADDS, SUB, SUBS, ORR, CSEL and CSINV, and those of MOVZ, NOP,
LDRB, ADD (immediate), LDR and STR. Their twenty-one rules that retire give `PC + 4`, added
on 64 bits: `address_of_next_instruction = address_of_current_instruction +
size_of_executed_instruction` (Arm ARM D7.2.1, p. D7-7640). These are `add`, `adds`, `sub`,
`subs`, `cselHolds`, `cselElse`, `csinvHolds`, `csinvElse`, `orr`, `movz`, `nop`,
`ldrbOffset`, `ldrbPre`, `ldrbPost`, `addImm`, `ldrOffset`, `ldrPre`, `ldrPost`,
`strOffset`, `strPre` and `strPost`. So do the rules `bCondNotTaken`, `cbzNotTaken` and
`cbnzNotTaken`: a branch that is not taken does not set the PC. Four rules set the PC:
`ret` to the register value, and `bCondTaken`, `cbzTaken` and `cbnzTaken` to the address of
the instruction plus the offset. The nine `…Fault` rules of LDRB, LDR and STR end in
`dataFault` and the rule `brk` ends in `trapped`; these outcomes have no state and so no
PC.

At `lastInstrAddress` (`0xFFFF_FFFF_FFFF_FFFC`) the sum `PC + 4` wraps to 0, where Arm says
the PC "becomes UNKNOWN" (Arm ARM D7.2.1, p. D7-7640). The rules of `ExecRel` have this
case too, as `Instr.exec` has. The guard for that address is no part of the rules of
`ExecRel`. It is the rule `lastAddress` of `Step`, as in the runner it is in `MState.step`:
neither executes an instruction there.

## RET: what is left out

`BranchTo` (`shared_pseudocode.xml:43544-43568`) computes
`let target_vaddress : bits(64) = AArch64_BranchAddr(target[63:0], PSTATE.EL);` and ends
with `_PC = target_vaddress;`. The rule `ret` keeps that much: the PC becomes `X{}(n)`.

Left out, as under "Not modelled" in `Silmaril.Machine.AArch64.Step.Defs`:

* the Guarded Control Stack block (FEAT_GCS), `ret.xml:107-110`;
* `BTypeNext`, `ret.xml:113`;
* in `BranchTo`: `Hint_Branch` (`shared_pseudocode.xml:43546`), `BRBEBranch`
  (`43553-43558`) and `SPEBranch` (`43561-43563`).

Address tagging is taken to be off. `AArch64_BranchAddr`
(`shared_pseudocode.xml:41108-41119`) returns the address unchanged when `msbit == 63`.
With address tagging on for instruction addresses, bits 63:56 of the PC are not taken from
the register (Arm ARM D8.8.2). See "Assumptions" in `Silmaril.Machine.AArch64.Step.Defs`.

## B.cond: the target, and what is left out

**The target.** The page computes `PC64() + offset`. `PC64` is `return _PC;`
(`shared_pseudocode.xml:20802-20805`), so the base is the address of the B.cond itself, not
of the next instruction. The rule `bCondTaken` gives `PC + Spec.branchOffset imm19`, added
on 64 bits. A `BitVec` addition wraps, as the page's addition on `bits(64)` does. Arm's
sentence that the PC "becomes UNKNOWN" (Arm ARM D7.2.1, p. D7-7640) is about "the address
calculation performed after executing an instruction", the `+ 4` of sequential execution,
not about a branch target. The rule wraps the target and makes no further claim. The offset
is a multiple of 4, so the target is aligned when the PC is.

**Not taken.** `BranchNotTaken` (`shared_pseudocode.xml:47674-47681`) is, in full,
`let branchtaken : boolean = FALSE;`, a call of `SPEBranch` under
`if IsFeatureImplemented(FEAT_SPE)`, and `return;`. FEAT_SPE is not in Armv8.0, and the
call changes no state of the model. So the rule `bCondNotTaken` changes the PC only, to
`PC + 4`.

**Nothing else changes.** Neither branch of the page writes a register, a flag or memory.

Left out in `bCondTaken`, as for RET: `Hint_Branch`, `BRBEBranch` and `SPEBranch` in
`BranchTo`, and address tagging is taken to be off.

## CBZ and CBNZ

The branch is that of B.cond: the same `BranchTo{64}(PC64() + offset, …)` and the same
`BranchNotTaken`, with the same offset, so the two sections above hold for the rules
`cbzTaken`, `cbnzTaken`, `cbzNotTaken` and `cbnzNotTaken` as they do for `bCondTaken` and
`bCondNotTaken`. What differs is the test.

* **The register.** `X{datasize}(t)`: register 31 is the zero register, so `CBZ WZR`
  always branches and `CBNZ XZR` never does. At 32 bits `X{32}(t)` is bits 31:0 of the
  register, so bits 63:32 do not count: a register that holds `0xDEADBEEF_00000000` is
  zero for `CBZ W`.
* **The test.** `IsZero(operand1)`. The rules state it on the number: the value read, as a
  natural number, is 0 (`cbzTaken`, `cbnzNotTaken`) or is not 0 (`cbzNotTaken`,
  `cbnzTaken`).
* **Nothing else changes.** No register, no flag and no memory is written
  (`ExecRel.compareBranch_pc_only` in `Silmaril.Machine.AArch64.Rel.Thms`).

## LDRB: the address, the order, and what is left out

**The base.** Register `rn` read at 64 bits, with 31 as the stack pointer
(`State.readXSP`). The call of `CheckSPAlignment()` in that branch is not in the rules of
`ExecRel`: the six rules for LDRB hold at every value of the stack pointer. The check is
the rule `spMisaligned` of `Step`.

**The address.** The base for post-index, and the base plus the offset for the unsigned
offset and for pre-index. `AddressAdd` is the sum on 64 bits, which wraps; the pointer
check in it is off without FEAT_CPA2, which is not in Armv8.0
(`shared_pseudocode.xml:43839-43844`, `13979-13983`). The offset is a number: `imm12` from
0 to 4095, or `imm9` from -256 to 255, as a 64-bit vector (two's complement for a negative
one).

**The read.** `loadByte`: one byte, which needs read permission; one byte is always
aligned. If it fails, the rule is a `…Fault` rule and the outcome is `dataFault`: a Data
Abort, with no state. The read comes before both writes (`ldrb_imm.xml:320` before `:321`
and `:323-334`), so nothing is written. The target register does not matter for this:
`LDRB WZR, [X0]` reads, and faults if the read fails
(`ExecRel.ldrb_zr_fault` in `Silmaril.Machine.AArch64.Rel.Thms`).

**The writes.** First the target: `X{32}(t) = ZeroExtend{32}(data)`, a 32-bit write, so
bits 63:8 of the register become zero, and register 31 as the target is the zero register
and nothing is written. Then, for pre-index and post-index, the base register gets the
base plus the offset, with 31 as the stack pointer (`State.writeXSP`). For pre-index that
is the address that was read; for post-index it is not. The flags and the memory do not
change.

**Left out.** The access descriptor (`CreateAccDescGPR`, `ldrb_imm.xml:305-307`), which
changes no result in this model's memory; `wb_unknown`, which is false for every
instruction `decode` gives; exception entry for the Data Abort.

## LDR and STR

Both are LDRB with a wider access; what the section on LDRB says about the base, the
address, `AddressAdd` and what is left out holds for them. What differs:

* **The number of bytes.** `Mem{datasize}` reads or writes `datasize DIV 8` bytes
  (`shared_pseudocode.xml:16659`): four for `.w32` and eight for `.w64`. The rules write
  `w.bits / 8`. The bytes are little-endian: the byte at the address is bits 7:0 of the
  value (Arm ARM B2.9.1 with Figure B2-2, pp. B2-315 to B2-316).
* **The unsigned offset is scaled.** The address is the base plus `(w.bits / 8) × imm12`:
  `imm12` counts accesses, not bytes. `LDR X1, [X0, #8]` has `imm12 = 1`. A scaled offset
  "is encoded as a multiple of the transfer size" (Arm ARM C1.3.3, p. C1-356). The offset
  `imm9` of pre-index and post-index is in bytes and is not scaled.
* **No alignment premise.** An address that is not a multiple of the access size is read
  or written as any other. Arm: with `SCTLR_ELx.A` equal to 1 "an Alignment fault is
  generated", and with 0 "An unaligned access is performed." (Arm ARM B2.8.2.1.1,
  p. B2-312.) The model assumes `SCTLR_EL1.A = 0`, Normal memory and no watchpoints
  ("Assumptions" in `Silmaril.Machine.AArch64.Step.Defs`).
* **A span that passes `2^64` fails.** `load` and `store` refuse it, so the rule is a
  `…Fault` rule and the outcome is `dataFault`. This is a chosen behaviour, one of those
  Arm permits: "the virtual address accessed for the bytes above this boundary is UNKNOWN"
  (Arm ARM D7.2.1, p. D7-7640), and "It is permitted for the UNKNOWN address used to be a
  fixed value such that it always generates an MMU fault." (Arm ARM K1.2.9, p. K1-16818.)

**LDR: the read comes before the writes.** `ldr_imm_gen.xml:395` before `:396` and
`:398-409`. If the read fails, the rule is `ldrOffsetFault`, `ldrPreFault` or
`ldrPostFault`, and the outcome is `dataFault`, which carries no state; `LDR XZR, [X0]`
reads, and faults if the read fails (`ExecRel.ldr_zr_fault` in
`Silmaril.Machine.AArch64.Rel.Thms`). Otherwise the target is written with
`X{regsize}(t) = ZeroExtend{regsize}(data)`: at 32 bits bits 63:32 of the register become
zero (`ExecRel.ldr_w32_high`), and register 31 as the target is the zero register. Then
the writeback, as for LDRB. The memory and the flags do not change (`ExecRel.ldr_frame`).

**STR: the write comes before the writeback.** `str_imm_gen.xml:395` before `:397-406`.

* **The value.** `data = X{datasize}(t)` (`str_imm_gen.xml:392`), read from the state
  before the instruction: register 31 is the zero register, so `STR XZR` stores zeros,
  and a 32-bit store takes bits 31:0. The rules state it as the number of
  `State.readX w rt`, in `w.bits / 8` bytes.
* **The write.** `store`: every byte needs write permission; read permission is not
  needed. If it fails, the rule is `strOffsetFault`, `strPreFault` or `strPostFault`, and
  the outcome is `dataFault`, which carries no state: the rules say nothing about the
  memory or a register after a failed store. In the memory layer a store is
  all-or-nothing: `store` gives no memory when it fails. Arm allows more for an
  instruction "that performs more than one single-copy atomic memory access", as an
  unaligned store is: "the values in registers or memory affected by the instruction can
  be UNKNOWN", under the conditions listed there (Arm ARM D1.4.1.4, R_TNVSL, p. D1-7214).
  The all-or-nothing store is the contract the model chooses, not a claim about hardware.
* **After it.** The memory is the one `store` gives: the bytes written, every other byte
  as before (`ExecRel.str_memory`). For pre-index and post-index the base register gets
  the base plus the offset; no other register and no flag changes (`ExecRel.str_frame`,
  `ExecRel.str_offset_core`). STR is the only instruction whose rules change the memory
  (`ExecRel.memory_unchanged`).
* **Left out.** `rt_unknown`, which is false for every instruction `decode` gives.

## BRK: what is kept

The Operation section is one call, `AArch64_SoftwareBreakpoint(comment)` (`brk.xml:95`),
and that function (`shared_pseudocode.xml:11896-11915`) is the entry to the Breakpoint
Instruction exception: it puts the immediate in the syndrome
(`except.syndrome.iss[15:0] = immediate;`), takes the address of the BRK itself as the
return address (`let preferred_exception_return : bits(64) = ThisInstrAddr{}();`) and calls
`AArch64_TakeException`. The model has no exception entry. The rule `brk` keeps one thing:
the outcome is `trapped imm16`, with the 16-bit immediate of the instruction.

* **No state.** `trapped` carries no successor state, so the rule says nothing about a
  register, a flag, the memory or the PC after a BRK. In particular it does not say that
  the PC advances: on hardware the return address "is the address of the breakpoint
  instruction, not the next instruction" (Arm ARM D2.7.3.2, p. D2-7295).
* **Always.** The rule has no premise. "There is no enable control for Breakpoint
  Instruction exceptions" (Arm ARM D2.7.1, p. D2-7294).
* **Left out.** The syndrome register (EC "0x3C for an A64 BRK instruction", and "ISS[15:0]
  The PE copies the instruction Comment field value into here", Arm ARM D2.7.3.1, Table
  D2-7, p. D2-7295), the routing to EL1 or EL2, and `SetBTypeCompatible(TRUE)` of the
  Decode section, which is under FEAT_BTI and so not in Armv8.0.

## ADD (immediate): register 31 and the immediate

* **The source.** `if n == 31 then SP{datasize}() else X{datasize}(n)`: register 31 is the
  stack pointer, at 32 bits its bits 31:0 (`State.readXSP`). In ADD (shifted register) the
  same field value is the zero register.
* **The immediate.** The number `imm12`, from 0 to 4095, and with `LSL #12` that number
  times 4096 (`Spec.addSubImmValue`). It never wraps: it is below `2 ^ 24`.
* **The sum.** `AddWithCarry` with carry-in 0, of which the page keeps the result and drops
  the flags (`(result, -)`). The rule uses the first component of `Spec.addWithCarry`. The
  sum wraps at the data size.
* **The destination.** `if d == 31 then SP{64}() = ZeroExtend{64}(result) else
  X{datasize}(d) = result` (`State.writeXSP`): register 31 is the stack pointer, and no X
  register changes then. A 32-bit ADD clears bits 63:32 of what it writes, of the stack
  pointer too.
* **Nothing else changes.** No flag and no memory (`ExecRel.addImm_frame` in
  `Silmaril.Machine.AArch64.Rel.Thms`).
* **No stack-pointer check.** The Operation section has no call of `CheckSPAlignment()`,
  and `Instr.checksSPAlignment` is false for the instruction. So the rule `spMisaligned` of
  `Step` never applies to it: `ADD SP, SP, #16` retires at every value of the stack
  pointer.
* **The alias.** MOV (to/from SP) (`add_addsub_imm.xml:30`; Arm ARM C6.2.278, p. C6-2441)
  is this rule with `imm12 = 0`, no shift, and 31 as source or destination.

## A whole step: `Step`

`Step m o` has five rules. They follow the six steps listed under "One step" in
`Silmaril.Machine.AArch64.Step.Defs`; the rule `fetchFails` covers the first two.

1. `fetchFails`: `fetch` gives no word at the PC. The outcome is `fetchFault`. `fetch`
   fails when PC bits `[1:0]` are not `00`, or when the read of four bytes at the PC with
   execute permission fails.
2. `decodeRejects`: a word is fetched and `decode` gives `none` for it. The outcome is
   `unsupported word`.
3. `lastAddress`: a word is fetched and the PC is `lastInstrAddress`
   (`0xFFFF_FFFF_FFFF_FFFC`). The outcome is `unsupported word`.
4. `spMisaligned`: a word is fetched, it decodes to an instruction that calls
   `CheckSPAlignment()` (`Instr.checksSPAlignment`: a load or a store whose base register
   is 31), and the stack pointer is not a multiple of 16. The outcome is `unsupported word`.
5. `executes`: a word is fetched, it decodes to `instr`, the PC is not `lastInstrAddress`,
   `ExecRel instr m o` holds, and the stack pointer is a multiple of 16 if `instr` calls
   `CheckSPAlignment()`. The outcome is `o`.

**The Arm lines.**

* `fetchFails`, a misaligned PC. `AArch64_CheckPCAlignment`,
  `shared_pseudocode.xml:11346-11353`:

  ```
  let pc : bits(64) = ThisInstrAddr{}();
  if pc[1:0] != '00' then
      AArch64_PCAlignmentFault();
  end;
  ```

  R_QCCWG: "If bits [1:0] of the PC are not 0b00, there is a misaligned PC." R_SJLDM: "The
  execution of an instruction with a misaligned PC generates a synchronous PC Alignment
  exception on that instruction." (Arm ARM D1.4.10.1, p. D1-7258.)
* `fetchFails`, the read fails. "A64 instructions have a fixed length of 32 bits and are
  always little-endian." (Arm ARM B2.9.2, p. B2-316.) Of the three permissions of a region
  the model's fetch tests execute only: the `AccessType_IFETCH` branch of
  `AArch64_S1CheckPermissions`, `shared_pseudocode.xml:26476-26488`, faults when
  `s1perms.x == '0'`, and does not test read permission. That branch has two more causes
  of a fault that the model does not have: a permission overlay and Device memory. In Arm
  the alignment check comes first: the list of Arm ARM D1.4.5.6, R_ZFGJP (pp. D1-7230 to
  D1-7231), has "PC alignment fault exception" at priority 6 and "Instruction Abort
  exceptions, including exceptions generated by an MMU fault for the translation of an
  instruction fetch, that are not covered by priorities 9 or 11" at priority 8. The model
  merges the two exceptions into the one outcome `fetchFault` (see "What is merged:
  `fetchFault`" in `Silmaril.Machine.AArch64.Step.Defs`), so the rule has one premise for
  both, and no statement about `Step` shows which check came first.
* `decodeRejects`. "An attempt to execute an unallocated instruction is UNDEFINED, unless
  the behavior is otherwise defined in this Manual." (Arm ARM C1.1, p. C1-347.) `decode`
  also gives `none` for allocated instructions outside the modelled slice. Two kinds of
  word that give `none` are neither: an LDRB, LDR or STR with writeback and
  `Rn = Rt ≠ 31`, which is an instruction of the slice and CONSTRAINED UNPREDICTABLE, and
  a hint word that is not allocated, which Arm makes a NOP (both under "Words that decode
  to `none`" in `Silmaril.Machine.AArch64.Decode.Defs`). So `unsupported` is wider than
  UNDEFINED, and it is no claim about hardware.
* `lastAddress`. "If the address calculation performed after executing an instruction
  overflows 0xFFFF_FFFF_FFFF_FFFF, the program counter becomes UNKNOWN." (Arm ARM D7.2.1,
  p. D7-7640.) The model makes no claim at that PC. This is wider than what Arm leaves
  open: for an instruction that does not branch Arm makes only the PC UNKNOWN, and RET and
  a B.cond, CBZ or CBNZ that is taken set the PC themselves (see "The last instruction
  address" in `Silmaril.Machine.AArch64.Step.Defs`).
* `spMisaligned`. The Operation section of a load or a store whose base register is 31
  begins (`ldrb_imm.xml:309-311`, `ldr_imm_gen.xml:384-386`, `str_imm_gen.xml:377-379`)

  ```
  if n == 31 then
      CheckSPAlignment();
      address = SP{64}();
  ```

  and `CheckSPAlignment` (`shared_pseudocode.xml:16622-16637`) has, at EL0,
  `stack_align_check = (SCTLR_ELx().SA0 != '0');` and then

  ```
  if stack_align_check && sp != AlignDownSize(sp, 16) then
      AArch64_SPAlignmentFault();
  end;
  ```

  R_RDMXG: "When the SP is used as the base address of a calculation, regardless of any
  offset applied by the instruction, if bits [3:0] of the SP are not 0b0000, there is a
  misaligned SP." (Arm ARM D1.4.10.2, p. D1-7259.) About `SCTLR_EL1.SA0`: "On a Warm reset,
  this field resets to an architecturally UNKNOWN value." (Arm ARM D24.2.174, p. D24-9716.)
  The model has no system registers and assumes no value for the bit, so it makes no claim
  about a load or a store through a misaligned stack pointer. This is wider than what Arm
  leaves open: with SA0 = 0 the access is defined. The check comes before the access: in
  R_ZFGJP (Arm ARM D1.4.5.6, p. D1-7236) "An SP alignment fault" has priority 42 and the
  Data Abort for an MMU fault priority 45. So the rule has no premise about the access,
  and the outcome is `unsupported word`, not `dataFault`, also when the bytes could not be
  read or written. The rule states the alignment as `SP mod 16 ≠ 0`, the form of
  `sp != AlignDownSize(sp, 16)`.
* `executes`. The Operation section of the instruction's page, through `ExecRel`. Its last
  premise is the other side of `spMisaligned`: if the instruction calls
  `CheckSPAlignment()`, the stack pointer is a multiple of 16.

**Rules 2 and 3 overlap, and rules 3 and 4.** `lastAddress` has no premise about `decode`.
At `lastInstrAddress` a fetched word gives `unsupported word` whether or not it decodes.
When the word there does not decode, `decodeRejects` and `lastAddress` both apply, and they
give the same outcome. `spMisaligned` has no premise about the PC. When a load or a store
with the stack pointer as its base is fetched at `lastInstrAddress` while the stack pointer
is misaligned, `lastAddress` and `spMisaligned` both apply, and they give the same outcome.
`spMisaligned` never overlaps `decodeRejects`: one needs a word that decodes and the other
a word that does not. So the rules still allow exactly one outcome in every state
(`Step.unique` and `Step.of_step` in `Silmaril.Machine.AArch64.Rel.Thms`).

**Shared with the runner.** `fetch`, `decode`, `lastInstrAddress` and
`Instr.checksSPAlignment`, and through `ExecRel` its functions `loadByte`, `load`, `store`,
`State.readX`, `State.readXSP`, `State.writeX`, `State.writeXSP`, `State.setPC`, `State.setNZCV` and
`shiftReg`, and the `|||` of ORR. None of them has a second version. A mistake in a shared
piece is in both the rules and the runner: for example a word that `decode` takes for the
wrong instruction, a wrong permission test in `fetch`, or an instruction that
`Instr.checksSPAlignment` leaves out.

**No instruction behaviour is added.** What an instruction does is in `ExecRel` alone. The
rule `executes` passes the outcome of `ExecRel` on. `Step` adds the four ways a step ends
without executing an instruction, and the conditions under which one is executed.

**How independent `Step` is of the runner.** Less than `ExecRel` is. The premises of the
five rules are the hypotheses of five statements about the runner in
`Silmaril.Machine.AArch64.Step.Thms`: `MState.step_fetchFault`,
`MState.step_unsupported_of_decode_none`, `MState.step_unsupported_of_last_address`,
`MState.step_unsupported_of_sp_misaligned` and `MState.step_of_fetch_decode`, with
`ExecRel` in the place of `Instr.exec` in the last. One thing in `Step` is computed in a
second way: the test of the stack pointer, `mod 16` in the rules and bits 3:0 in the runner
(`spAligned_iff`). The other pieces where the two descriptions differ, the flags, the
conditions, the offsets and the values, are inside `ExecRel`. What `Step` states by itself
is which of the five ways a step ends under which conditions, and with which word.

**Agreement.** `Step.iff_step` in `Silmaril.Machine.AArch64.Rel.Thms`: `Step m o` holds
exactly when `MState.step m` is `o`. It shows that the rules and the runner put fetch,
decode, the two guards and execute together in the same way. It does not check the shared
pieces, and it says nothing about hardware.

## Compared with sail-arm

The rules were compared with sail-arm at revision
`329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`, file `instrs64.sail`:

* `ret`: branch to register, `3721-3775`;
* `add`, `adds`, `sub`, `subs`: add/subtract (shifted register), `434-451`;
* `cselHolds`, `cselElse`, `csinvHolds`, `csinvElse`: conditional select, `10051-10073`;
* `orr`: logical (shifted register), `1753-1780`, with the ORR decode clause `2139-2188`,
  whose pattern fixes `opc = 01` and `N = 0` and which then gives `LogicalOp_ORR`,
  `invert = false` and `setflags = false`;
* `bCondTaken`, `bCondNotTaken`: conditional branch, `2663-2672`, with its decode clause
  `2674-2680` for the offset; `BranchNotTaken`, `v8_base.sail:35676-35685`;
* `cbzTaken`, `cbzNotTaken`, `cbnzTaken`, `cbnzNotTaken`: compare and branch, `6572-6584`,
  with its decode clauses `6586-6622`. Sail has one execute function with the argument
  `iszero` and the test `IsZero(operand1) == iszero`;
* `movz`: move wide, `38719-38737`, with the MOVZ decode clause `38817-38854`. Sail's
  function covers MOVN and MOVK too, and asserts `pos + 15 < datasize`;
* `nop`: `4197-4199` and `5423-5428`;
* `ldrbOffset`, `ldrbPre`, `ldrbPost` and their three `…Fault` rules: the load,
  `32817-32882`, with the three LDRB decode clauses `33144-33226` (post-indexed),
  `33230-33312` (pre-indexed) and `33316-33398` (unsigned immediate). Sail's load adds
  `address + offset` directly, where the XML calls `AddressAdd`; it has a syndrome call
  (`AArch64_SetLSInstructionSyndrome`) before the read when there is no writeback, and a
  hook for the Statistical Profiling Extension at the end;
* `brk`: the execute function `4119-4123`, which calls
  `AArch64_SoftwareBreakpoint(comment)` as the XML does, with its decode function
  `4125-4133`;
* `addImm`: add/subtract (immediate), `585-613`, with the ADD decode clause `615-646`.
  Sail has one execute function for ADD, ADDS, SUB and SUBS with the arguments `setflags`
  and `sub_op`; with both false it is the Operation section of the ADD page. Its decode
  clause extends the immediate to the data size, where the XML does that in the Operation
  section;
* the six rules for LDR and the six for STR: the load and store, `32817-32882`, the same
  execute function as for LDRB, with the three LDR decode clauses `32884-33140` and the
  three STR decode clauses `34432-34688`. The differences in form are those of LDRB; and
  for the writeback overlap Sail calls `ConstrainUnpredictable`, which there is a stub
  with no default (`stubs.sail:140-142`).

No difference in the modelled behaviour was found. Sail's add/subtract clause writes the
flags before the register and the XML writes the register first; the two writes do not
affect each other. Sail's conditional branch reads the PC with `PC_read()`, where the XML
has `PC64()`. For an LDRB, LDR or STR with writeback and `Rn = Rt ≠ 31` Sail follows
`ConstrainUnpredictable`; `decode` gives `none` for such a word, so no rule applies in a
whole step. The rules were written from the XML, not from Sail.

The parts of a step in the premises of `Step` were compared with sail-arm's `__FetchInstr`
(`fetch.sail:194-206`) and `__InstructionExecute` (`fetch.sail:281-341`) at the same
revision; the attribution for that order is in `Silmaril.Machine.AArch64.Step.Defs`. Sail
has no counterpart of the rule `lastAddress`: after an instruction that did not branch it
adds the instruction length to the PC on 64 bits (`fetch.sail:331-333`). Its counterpart
of the rule `spMisaligned` is the call of `CheckSPAlignment()` in the load and store
(`instrs64.sail:32827-32829`), which reads `SCTLR_EL1.SA0`; the rule does not.

This is a handwritten model. It follows the Arm text; it makes no claim of equivalence
with the ASL or with Sail.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

open Silmaril.Process (Memory)

/-- `ExecRel instr m o`: executing the decoded instruction `instr` in the state `m` ends
with the outcome `o`. One rule for each Arm page and for each way the page can go.

Every register but the base of an LDRB, LDR or STR and the two registers of ADD
(immediate) is read and written with `X{}` (`State.readX`, `State.writeX`): 31 is the zero
register, and a 32-bit write clears bits 63:32 (`shared_pseudocode.xml:20846-20868`; Arm
ARM C1.2.6.1, p. C1-351). The base of an LDRB, LDR or STR is read and written back with 31
as the stack pointer (`State.readXSP`, `State.writeXSP`; `ldrb_imm.xml:309-314`,
`:329-333`, and the same lines of the other two pages), and so are the source and the
destination of ADD (immediate) (`add_addsub_imm.xml:188`, `:194-198`). The register that
STR stores is read with `X{}`: 31 is the zero register (`str_imm_gen.xml:392`). Operands
and flags are read from the incoming state `m`. The twenty-one rules that retire for
instructions that do not branch, and `bCondNotTaken`, `cbzNotTaken` and `cbnzNotTaken`,
give `PC + 4`, added on 64 bits (Arm ARM D7.2.1, p. D7-7640). The nine `…Fault` rules of
LDRB, LDR and STR end in `dataFault`, and the rule `brk` ends in `trapped`. The rules
`strOffset`, `strPre` and `strPost` change the memory; no other rule does. The Arm lines
are quoted in the module documentation. -/
inductive ExecRel : Instr → MState → Outcome → Prop where
  /-- RET, `ret.xml:106-116` (Arm ARM C6.2.338): the PC becomes the 64-bit value of register
  `rn`, and nothing else changes. The target is `X{}(n)`; `BranchTo`
  (`shared_pseudocode.xml:43544-43568`) puts it in the PC. Address tagging is taken to be
  off. The GCS block, `BTypeNext`, and the `Hint_Branch`, `BRBEBranch` and `SPEBranch` calls
  of `BranchTo` are left out (module documentation). -/
  | ret (m : MState) (rn : Reg) :
      ExecRel (.ret rn) m (.retired ⟨m.core.setPC (m.core.readX .w64 rn), m.memory⟩)
  /-- ADD (shifted register), `add_addsub_shift.xml:213-219` (Arm ARM C6.2.6): `rd` gets the
  result of `AddWithCarry(Rn, ShiftReg(Rm), '0')`, the flags stay, and the PC advances
  by 4. -/
  | add (m : MState) (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
      ExecRel (.addSubShifted w .add false rd rn rm shift amount) m
        (.retired ⟨(m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
          (shiftReg m.core w rm shift amount.toNat) false).1).setPC (m.core.pc + 4), m.memory⟩)
  /-- ADDS (shifted register), `adds_addsub_shift.xml:227-236` (Arm ARM C6.2.11): as ADD,
  and the flags become the four flags of the same `AddWithCarry`. The page writes the
  register first and the flags second. -/
  | adds (m : MState) (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
      ExecRel (.addSubShifted w .add true rd rn rm shift amount) m
        (.retired ⟨((m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
            (shiftReg m.core w rm shift amount.toNat) false).1).setNZCV
          (Spec.addWithCarry (m.core.readX w rn)
            (shiftReg m.core w rm shift amount.toNat) false).2).setPC (m.core.pc + 4), m.memory⟩)
  /-- SUB (shifted register), `sub_addsub_shift.xml:226-232` (Arm ARM C6.2.458): `rd` gets
  the result of `AddWithCarry(Rn, NOT ShiftReg(Rm), '1')`, the flags stay, and the PC
  advances by 4. The second operand is inverted and the carry-in is 1. -/
  | sub (m : MState) (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
      ExecRel (.addSubShifted w .sub false rd rn rm shift amount) m
        (.retired ⟨(m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
          (~~~shiftReg m.core w rm shift amount.toNat) true).1).setPC (m.core.pc + 4), m.memory⟩)
  /-- SUBS (shifted register), `subs_addsub_shift.xml:231-240` (Arm ARM C6.2.465): as SUB,
  and the flags become the four flags of the same `AddWithCarry`. CMP is this rule with
  `rd = 31`: the write to the zero register changes nothing. -/
  | subs (m : MState) (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
      ExecRel (.addSubShifted w .sub true rd rn rm shift amount) m
        (.retired ⟨((m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
            (~~~shiftReg m.core w rm shift amount.toNat) true).1).setNZCV
          (Spec.addWithCarry (m.core.readX w rn)
            (~~~shiftReg m.core w rm shift amount.toNat) true).2).setPC (m.core.pc + 4), m.memory⟩)
  /-- CSEL, `csel.xml:241-248` (Arm ARM C6.2.138), the `then` branch: if the condition holds
  on the incoming flags, `rd` gets the value of `rn`, and the PC advances by 4. The
  condition is read from Arm ARM C1.2.4, Table C1-1, p. C1-350. -/
  | cselHolds {m : MState} {cond : BitVec 4} (w : Width) (rd rn rm : Reg)
      (holds : Spec.condHolds cond m.core.nzcv = true) :
      ExecRel (.condSelect w .csel rd rn rm cond) m
        (.retired ⟨(m.core.writeX w rd (m.core.readX w rn)).setPC (m.core.pc + 4), m.memory⟩)
  /-- CSEL, `csel.xml:241-248` (Arm ARM C6.2.138), the `else` branch: if the condition does
  not hold on the incoming flags, `rd` gets the value of `rm`, and the PC advances by 4. -/
  | cselElse {m : MState} {cond : BitVec 4} (w : Width) (rd rn rm : Reg)
      (fails : Spec.condHolds cond m.core.nzcv = false) :
      ExecRel (.condSelect w .csel rd rn rm cond) m
        (.retired ⟨(m.core.writeX w rd (m.core.readX w rm)).setPC (m.core.pc + 4), m.memory⟩)
  /-- CSINV, `csinv.xml:258-265` (Arm ARM C6.2.142), the `then` branch: if the condition
  holds on the incoming flags, `rd` gets the value of `rn`, and the PC advances by 4. This
  branch is the same as that of CSEL. -/
  | csinvHolds {m : MState} {cond : BitVec 4} (w : Width) (rd rn rm : Reg)
      (holds : Spec.condHolds cond m.core.nzcv = true) :
      ExecRel (.condSelect w .csinv rd rn rm cond) m
        (.retired ⟨(m.core.writeX w rd (m.core.readX w rn)).setPC (m.core.pc + 4), m.memory⟩)
  /-- CSINV, `csinv.xml:258-265` (Arm ARM C6.2.142), the `else` branch: if the condition
  does not hold on the incoming flags, `rd` gets `NOT` of the value of `rm`, every bit
  inverted at the data size, and the PC advances by 4. -/
  | csinvElse {m : MState} {cond : BitVec 4} (w : Width) (rd rn rm : Reg)
      (fails : Spec.condHolds cond m.core.nzcv = false) :
      ExecRel (.condSelect w .csinv rd rn rm cond) m
        (.retired ⟨(m.core.writeX w rd (~~~(m.core.readX w rm))).setPC (m.core.pc + 4),
          m.memory⟩)
  /-- ORR (shifted register), `orr_log_shift.xml:229-233` (Arm ARM C6.2.302): `rd` gets
  `Rn OR ShiftReg(Rm)`, the bitwise OR at the data size, the flags stay, and the PC
  advances by 4. All four shifts are allowed, ROR too. MOV (register) is this rule with
  `rn = 31`, `shift = .lsl` and `amount = 0`: the first operand is the zero register. -/
  | orr (m : MState) (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
      ExecRel (.logicalShifted w .orr rd rn rm shift amount) m
        (.retired ⟨(m.core.writeX w rd (m.core.readX w rn |||
          shiftReg m.core w rm shift amount.toNat)).setPC (m.core.pc + 4), m.memory⟩)
  /-- B.cond, `b_cond.xml:167-172` (Arm ARM C6.2.34), the `then` branch: if the condition
  holds on the incoming flags, the PC becomes the address of this instruction plus the
  offset, and nothing else changes. The offset is `imm19` times 4, with `imm19` read as a
  signed number (`b_cond.xml:160`; `Spec.branchOffset`). The sum is on 64 bits and wraps.
  The condition is read from Arm ARM C1.2.4, Table C1-1, p. C1-350. `BranchTo`
  (`shared_pseudocode.xml:43544-43568`) puts the target in the PC; address tagging is taken
  to be off, and its `Hint_Branch`, `BRBEBranch` and `SPEBranch` calls are left out (module
  documentation). -/
  | bCondTaken {m : MState} {cond : BitVec 4} (imm19 : BitVec 19)
      (holds : Spec.condHolds cond m.core.nzcv = true) :
      ExecRel (.bCond cond imm19) m
        (.retired ⟨m.core.setPC (m.core.pc + Spec.branchOffset imm19), m.memory⟩)
  /-- B.cond, `b_cond.xml:167-172` (Arm ARM C6.2.34), the `else` branch: if the condition
  does not hold on the incoming flags, the PC advances by 4 and nothing else changes.
  `BranchNotTaken` (`shared_pseudocode.xml:47674-47681`) changes no state of the model, so
  the PC is that of an instruction that does not branch (Arm ARM D7.2.1, p. D7-7640). The
  offset is not used. -/
  | bCondNotTaken {m : MState} {cond : BitVec 4} (imm19 : BitVec 19)
      (fails : Spec.condHolds cond m.core.nzcv = false) :
      ExecRel (.bCond cond imm19) m (.retired ⟨m.core.setPC (m.core.pc + 4), m.memory⟩)
  /-- CBZ, `cbz.xml:119-125` (Arm ARM C6.2.78, p. C6-1943), the `then` branch: if register
  `rt`, read with `X{}` at the data size, is zero as a number, the PC becomes the address
  of this instruction plus the offset, and nothing else changes. The offset is `imm19`
  times 4, with `imm19` read as a signed number (`cbz.xml:104`; `Spec.branchOffset`). The
  sum is on 64 bits and wraps. `BranchTo` is as for `bCondTaken`. -/
  | cbzTaken {m : MState} (w : Width) (rt : Reg) (imm19 : BitVec 19)
      (zero : (m.core.readX w rt).toNat = 0) :
      ExecRel (.compareBranch w .cbz rt imm19) m
        (.retired ⟨m.core.setPC (m.core.pc + Spec.branchOffset imm19), m.memory⟩)
  /-- CBZ, `cbz.xml:119-125` (Arm ARM C6.2.78, p. C6-1943), the `else` branch: if register
  `rt` is not zero, the PC advances by 4 and nothing else changes (`BranchNotTaken`, as
  for `bCondNotTaken`). The offset is not used. -/
  | cbzNotTaken {m : MState} (w : Width) (rt : Reg) (imm19 : BitVec 19)
      (nonzero : (m.core.readX w rt).toNat ≠ 0) :
      ExecRel (.compareBranch w .cbz rt imm19) m
        (.retired ⟨m.core.setPC (m.core.pc + 4), m.memory⟩)
  /-- CBNZ, `cbnz.xml:119-125` (Arm ARM C6.2.77, p. C6-1942), the `then` branch,
  `if !IsZero(operand1)`: if register `rt` is not zero, the PC becomes the address of this
  instruction plus the offset (`cbnz.xml:104`; `Spec.branchOffset`), and nothing else
  changes. -/
  | cbnzTaken {m : MState} (w : Width) (rt : Reg) (imm19 : BitVec 19)
      (nonzero : (m.core.readX w rt).toNat ≠ 0) :
      ExecRel (.compareBranch w .cbnz rt imm19) m
        (.retired ⟨m.core.setPC (m.core.pc + Spec.branchOffset imm19), m.memory⟩)
  /-- CBNZ, `cbnz.xml:119-125` (Arm ARM C6.2.77, p. C6-1942), the `else` branch: if
  register `rt` is zero, the PC advances by 4 and nothing else changes. -/
  | cbnzNotTaken {m : MState} (w : Width) (rt : Reg) (imm19 : BitVec 19)
      (zero : (m.core.readX w rt).toNat = 0) :
      ExecRel (.compareBranch w .cbnz rt imm19) m
        (.retired ⟨m.core.setPC (m.core.pc + 4), m.memory⟩)
  /-- MOVZ, `movz.xml:151-155` (Arm ARM C6.2.285, pp. C6-2453 to C6-2454): `rd` gets the 16-bit
  immediate shifted left by `16 * hw`, that is the number `imm16` times `2^(16 * hw)`
  (`movz.xml:119`, `:127`, `:135`; `Spec.moveWideValue`), the flags stay, and the PC
  advances by 4. The write is `X{datasize}`: register 31 is the zero register, and a 32-bit
  write clears bits 63:32. MOV (wide immediate) is this rule (`movz.xml:20-22`). -/
  | movz (m : MState) (w : Width) (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) :
      ExecRel (.moveWide w .movz rd imm16 hw) m
        (.retired ⟨(m.core.writeX w rd (Spec.moveWideValue w imm16 hw)).setPC (m.core.pc + 4),
          m.memory⟩)
  /-- NOP, `nop.xml:95` (Arm ARM C6.2.299, p. C6-2483): "This instruction does nothing,
  other than advance the value of the program counter by 4." (`nop.xml:13-14`.) -/
  | nop (m : MState) : ExecRel .nop m (.retired ⟨m.core.setPC (m.core.pc + 4), m.memory⟩)
  /-- LDRB with an unsigned offset, `ldrb_imm.xml:303-334` with `wback = FALSE` and
  `postindex = FALSE` (Arm ARM C6.2.220, pp. C6-2313 to C6-2315), when the read succeeds. The
  address is the base, register `rn` with 31 as the stack pointer, plus the number `imm12`
  (`ldrb_imm.xml:276`), added on 64 bits. The byte there is read with read permission.
  `rt` gets the byte as a 32-bit number, written with `X{32}`: bits 63:8 of the register
  become zero, and register 31 is the zero register. The base register is not written, and
  the PC advances by 4. -/
  | ldrbOffset {m : MState} {byte : BitVec 8} (rt rn : Reg) (imm12 : BitVec 12)
      (loaded : loadByte m.memory (m.core.readXSP .w64 rn + BitVec.ofNat 64 imm12.toNat) =
        some byte) :
      ExecRel (.loadStoreImm .ldrb rt rn (.unsignedOffset imm12)) m
        (.retired ⟨(m.core.writeX .w32 rt (BitVec.ofNat 32 byte.toNat)).setPC (m.core.pc + 4),
          m.memory⟩)
  /-- LDRB with an unsigned offset when the read fails: the outcome is `dataFault` (Arm:
  Data Abort), with no state. The read (`ldrb_imm.xml:320`) comes before the register write
  (`:321`), so nothing is written, whatever `rt` is: a load into register 31 faults too. -/
  | ldrbOffsetFault {m : MState} (rt rn : Reg) (imm12 : BitVec 12)
      (failed : loadByte m.memory (m.core.readXSP .w64 rn + BitVec.ofNat 64 imm12.toNat) =
        none) :
      ExecRel (.loadStoreImm .ldrb rt rn (.unsignedOffset imm12)) m .dataFault
  /-- LDRB with pre-index, `ldrb_imm.xml:303-334` with `wback = TRUE` and
  `postindex = FALSE` (Arm ARM C6.2.220, pp. C6-2313 to C6-2315), when the read succeeds. The
  address is the base plus `imm9` read as a signed number (`ldrb_imm.xml:268`), added on 64 bits.
  `rt` gets the byte as a 32-bit number; then the base register gets that same address,
  with 31 as the stack pointer (`ldrb_imm.xml:323-334`); the PC advances by 4. -/
  | ldrbPre {m : MState} {byte : BitVec 8} (rt rn : Reg) (imm9 : BitVec 9)
      (loaded : loadByte m.memory (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt) =
        some byte) :
      ExecRel (.loadStoreImm .ldrb rt rn (.preIndex imm9)) m
        (.retired ⟨((m.core.writeX .w32 rt (BitVec.ofNat 32 byte.toNat)).writeXSP .w64 rn
          (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)).setPC (m.core.pc + 4),
          m.memory⟩)
  /-- LDRB with pre-index when the read fails: `dataFault`. Neither the target nor the base
  register is written. -/
  | ldrbPreFault {m : MState} (rt rn : Reg) (imm9 : BitVec 9)
      (failed : loadByte m.memory (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt) =
        none) :
      ExecRel (.loadStoreImm .ldrb rt rn (.preIndex imm9)) m .dataFault
  /-- LDRB with post-index, `ldrb_imm.xml:303-334` with `wback = TRUE` and
  `postindex = TRUE` (Arm ARM C6.2.220, pp. C6-2313 to C6-2315), when the read succeeds. The
  address is the base, with no offset. `rt` gets the byte as a 32-bit number; then the base register
  gets the base plus `imm9` read as a signed number (`ldrb_imm.xml:268`), with 31 as the
  stack pointer; the PC advances by 4. -/
  | ldrbPost {m : MState} {byte : BitVec 8} (rt rn : Reg) (imm9 : BitVec 9)
      (loaded : loadByte m.memory (m.core.readXSP .w64 rn) = some byte) :
      ExecRel (.loadStoreImm .ldrb rt rn (.postIndex imm9)) m
        (.retired ⟨((m.core.writeX .w32 rt (BitVec.ofNat 32 byte.toNat)).writeXSP .w64 rn
          (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)).setPC (m.core.pc + 4),
          m.memory⟩)
  /-- LDRB with post-index when the read fails: `dataFault`. Neither the target nor the
  base register is written. -/
  | ldrbPostFault {m : MState} (rt rn : Reg) (imm9 : BitVec 9)
      (failed : loadByte m.memory (m.core.readXSP .w64 rn) = none) :
      ExecRel (.loadStoreImm .ldrb rt rn (.postIndex imm9)) m .dataFault
  /-- BRK, `brk.xml:95` (Arm ARM C6.2.49, p. C6-1887): `AArch64_SoftwareBreakpoint(comment)`
  with `comment = imm16` (`brk.xml:76`). The outcome is `trapped imm16`, with no state: the
  rule says nothing about a register, a flag, the memory or the PC after the instruction.
  It has no premise: a BRK traps in every state. The exception entry is left out (module
  documentation, "BRK: what is kept"). -/
  | brk (m : MState) (imm16 : BitVec 16) : ExecRel (.brk imm16) m (.trapped imm16)
  /-- ADD (immediate), `add_addsub_imm.xml:188-198` (Arm ARM C6.2.5, p. C6-1814): `rd` gets
  the result of `AddWithCarry(Rn, imm, '0')`, the flags stay, the memory stays, and the PC
  advances by 4. Both registers have 31 as the stack pointer: `rn` is read with
  `SP{datasize}()` and `rd` is written with `SP{64}() = ZeroExtend{64}(result)` when the
  number is 31, and with `X{}` otherwise (`add_addsub_imm.xml:188`, `:194-198`). The
  immediate is the number `imm12`, and that number times 4096 with `LSL #12`
  (`add_addsub_imm.xml:138`, `:143-161`; p. C6-1813; `Spec.addSubImmValue`). There is no
  premise about the stack pointer: the page has no `CheckSPAlignment()`. MOV (to/from SP)
  (Arm ARM C6.2.278, p. C6-2441) is this rule (`add_addsub_imm.xml:30`). -/
  | addImm (m : MState) (w : Width) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) :
      ExecRel (.addSubImm w .add rd rn imm12 shift12) m
        (.retired ⟨(m.core.writeXSP w rd (Spec.addWithCarry (m.core.readXSP w rn)
          (Spec.addSubImmValue w imm12 shift12) false).1).setPC (m.core.pc + 4), m.memory⟩)
  /-- LDR with an unsigned offset, `ldr_imm_gen.xml:378-409` with `wback = FALSE` and
  `postindex = FALSE` (Arm ARM C6.2.216: the Operation section on p. C6-2305, the Decode
  lines of the form on p. C6-2304), when the read succeeds. The address is the base,
  register `rn` with 31 as the stack pointer, plus the number of bytes of the access times
  `imm12` (`ldr_imm_gen.xml:341`, `:349`): `4 × imm12` at 32 bits and `8 × imm12` at 64
  bits, added on 64 bits. The `w.bits / 8` bytes there (`bytes = size DIV 8`,
  `shared_pseudocode.xml:16659`) are read with read permission, lowest byte first; the
  address need not be a multiple of the size. `rt` gets the value as a number of the data
  size, written with `X{regsize}`: at 32 bits bits 63:32 of the register become zero, and
  register 31 is the zero register. The base register is not written, the memory and the
  flags stay, and the PC advances by 4. -/
  | ldrOffset {m : MState} (w : Width) {value : BitVec (8 * (w.bits / 8))} (rt rn : Reg)
      (imm12 : BitVec 12)
      (loaded : load m.memory
        (m.core.readXSP .w64 rn + BitVec.ofNat 64 (w.bits / 8 * imm12.toNat)) (w.bits / 8) =
          some value) :
      ExecRel (.loadStoreImm (.ldr w) rt rn (.unsignedOffset imm12)) m
        (.retired ⟨(m.core.writeX w rt (BitVec.ofNat w.bits value.toNat)).setPC
          (m.core.pc + 4), m.memory⟩)
  /-- LDR with an unsigned offset when the read fails: the outcome is `dataFault` (Arm:
  Data Abort), which carries no state. The read (`ldr_imm_gen.xml:395`) comes before the
  register write (`:396`), and it is done whatever `rt` is: a load into register 31 faults
  too. The read fails if a byte lies in no region, may not be read or has no stored value,
  or, by the model's choice, if the bytes would pass `2^64`. -/
  | ldrOffsetFault {m : MState} (w : Width) (rt rn : Reg) (imm12 : BitVec 12)
      (failed : load m.memory
        (m.core.readXSP .w64 rn + BitVec.ofNat 64 (w.bits / 8 * imm12.toNat)) (w.bits / 8) =
          none) :
      ExecRel (.loadStoreImm (.ldr w) rt rn (.unsignedOffset imm12)) m .dataFault
  /-- LDR with pre-index, `ldr_imm_gen.xml:378-409` with `wback = TRUE` and
  `postindex = FALSE` (Arm ARM C6.2.216: the Operation section on p. C6-2305, the Decode
  lines of the form on p. C6-2304), when the read succeeds. The address is the base plus
  `imm9` read as a signed number of bytes (`ldr_imm_gen.xml:325`), added on 64 bits; it is
  not scaled. `rt` gets the value; then the base register gets that same address, with 31
  as the stack pointer (`ldr_imm_gen.xml:398-409`); the PC advances by 4. -/
  | ldrPre {m : MState} (w : Width) {value : BitVec (8 * (w.bits / 8))} (rt rn : Reg)
      (imm9 : BitVec 9)
      (loaded : load m.memory (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)
        (w.bits / 8) = some value) :
      ExecRel (.loadStoreImm (.ldr w) rt rn (.preIndex imm9)) m
        (.retired ⟨((m.core.writeX w rt (BitVec.ofNat w.bits value.toNat)).writeXSP .w64 rn
          (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)).setPC (m.core.pc + 4),
          m.memory⟩)
  /-- LDR with pre-index when the read fails: the outcome is `dataFault`, which carries no
  state. -/
  | ldrPreFault {m : MState} (w : Width) (rt rn : Reg) (imm9 : BitVec 9)
      (failed : load m.memory (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)
        (w.bits / 8) = none) :
      ExecRel (.loadStoreImm (.ldr w) rt rn (.preIndex imm9)) m .dataFault
  /-- LDR with post-index, `ldr_imm_gen.xml:378-409` with `wback = TRUE` and
  `postindex = TRUE` (Arm ARM C6.2.216: the Operation section on p. C6-2305, the Decode
  lines of the form on p. C6-2303), when the read succeeds. The address is the base, with
  no offset. `rt` gets the value; then the base register gets the base plus `imm9` read as
  a signed number of bytes (`ldr_imm_gen.xml:325`), with 31 as the stack pointer; the PC
  advances by 4. -/
  | ldrPost {m : MState} (w : Width) {value : BitVec (8 * (w.bits / 8))} (rt rn : Reg)
      (imm9 : BitVec 9)
      (loaded : load m.memory (m.core.readXSP .w64 rn) (w.bits / 8) = some value) :
      ExecRel (.loadStoreImm (.ldr w) rt rn (.postIndex imm9)) m
        (.retired ⟨((m.core.writeX w rt (BitVec.ofNat w.bits value.toNat)).writeXSP .w64 rn
          (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)).setPC (m.core.pc + 4),
          m.memory⟩)
  /-- LDR with post-index when the read fails: the outcome is `dataFault`, which carries no
  state. -/
  | ldrPostFault {m : MState} (w : Width) (rt rn : Reg) (imm9 : BitVec 9)
      (failed : load m.memory (m.core.readXSP .w64 rn) (w.bits / 8) = none) :
      ExecRel (.loadStoreImm (.ldr w) rt rn (.postIndex imm9)) m .dataFault
  /-- STR with an unsigned offset, `str_imm_gen.xml:371-406` with `wback = FALSE` and
  `postindex = FALSE` (Arm ARM C6.2.415: the Operation section on p. C6-2730, the Decode
  lines on pp. C6-2728 to C6-2729), when the store succeeds. The address is the base,
  register `rn` with 31 as the stack pointer, plus the number of bytes of the access times
  `imm12`, as for LDR. The value is that of register `rt`, read with `X{datasize}`
  (`str_imm_gen.xml:392`): 31 is the zero register, and at 32 bits it is bits 31:0 of the
  register. Its `w.bits / 8` bytes are written, lowest byte first, to bytes that all have
  write permission; the address need not be a multiple of the size. The memory after the
  instruction is `memory'`, the one `store` gives. No register is written, the flags stay,
  and the PC advances by 4. -/
  | strOffset {m : MState} {memory' : Memory} (w : Width) (rt rn : Reg) (imm12 : BitVec 12)
      (stored : store m.memory
        (m.core.readXSP .w64 rn + BitVec.ofNat 64 (w.bits / 8 * imm12.toNat)) (w.bits / 8)
        (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) = some memory') :
      ExecRel (.loadStoreImm (.str w) rt rn (.unsignedOffset imm12)) m
        (.retired ⟨m.core.setPC (m.core.pc + 4), memory'⟩)
  /-- STR with an unsigned offset when the store fails: the outcome is `dataFault` (Arm:
  Data Abort), which carries no state. The store fails if a byte lies in no region or may
  not be written, or, by the model's choice, if the bytes would pass `2^64`. -/
  | strOffsetFault {m : MState} (w : Width) (rt rn : Reg) (imm12 : BitVec 12)
      (failed : store m.memory
        (m.core.readXSP .w64 rn + BitVec.ofNat 64 (w.bits / 8 * imm12.toNat)) (w.bits / 8)
        (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) = none) :
      ExecRel (.loadStoreImm (.str w) rt rn (.unsignedOffset imm12)) m .dataFault
  /-- STR with pre-index, `str_imm_gen.xml:371-406` with `wback = TRUE` and
  `postindex = FALSE` (Arm ARM C6.2.415: the Operation section on p. C6-2730, the Decode
  lines on pp. C6-2728 to C6-2729), when the store succeeds. The address is the base plus
  `imm9` read as a signed number of bytes, added on 64 bits. The bytes of `rt` are written
  there; then the base register gets that same address, with 31 as the stack pointer
  (`str_imm_gen.xml:397-406`); the PC advances by 4. The value stored is that of `rt`
  before the writeback. -/
  | strPre {m : MState} {memory' : Memory} (w : Width) (rt rn : Reg) (imm9 : BitVec 9)
      (stored : store m.memory (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)
        (w.bits / 8) (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) =
          some memory') :
      ExecRel (.loadStoreImm (.str w) rt rn (.preIndex imm9)) m
        (.retired ⟨(m.core.writeXSP .w64 rn
          (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)).setPC (m.core.pc + 4),
          memory'⟩)
  /-- STR with pre-index when the store fails: the outcome is `dataFault`, which carries no
  state. On the page the write (`str_imm_gen.xml:395`) comes before the writeback
  (`:397-406`). -/
  | strPreFault {m : MState} (w : Width) (rt rn : Reg) (imm9 : BitVec 9)
      (failed : store m.memory (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)
        (w.bits / 8) (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) = none) :
      ExecRel (.loadStoreImm (.str w) rt rn (.preIndex imm9)) m .dataFault
  /-- STR with post-index, `str_imm_gen.xml:371-406` with `wback = TRUE` and
  `postindex = TRUE` (Arm ARM C6.2.415: the Operation section on p. C6-2730, the Decode
  lines on pp. C6-2728 to C6-2729), when the store succeeds. The address is the base, with
  no offset. The bytes of `rt` are written there; then the base register gets the base plus
  `imm9` read as a signed number of bytes, with 31 as the stack pointer; the PC advances by
  4. -/
  | strPost {m : MState} {memory' : Memory} (w : Width) (rt rn : Reg) (imm9 : BitVec 9)
      (stored : store m.memory (m.core.readXSP .w64 rn) (w.bits / 8)
        (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) = some memory') :
      ExecRel (.loadStoreImm (.str w) rt rn (.postIndex imm9)) m
        (.retired ⟨(m.core.writeXSP .w64 rn
          (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)).setPC (m.core.pc + 4),
          memory'⟩)
  /-- STR with post-index when the store fails: the outcome is `dataFault`, which carries
  no state. -/
  | strPostFault {m : MState} (w : Width) (rt rn : Reg) (imm9 : BitVec 9)
      (failed : store m.memory (m.core.readXSP .w64 rn) (w.bits / 8)
        (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) = none) :
      ExecRel (.loadStoreImm (.str w) rt rn (.postIndex imm9)) m .dataFault

/-- The address at which a load or a store with the base register `rn` and the form `index`
makes its access, as the rules state it: the base, register `rn` read at 64 bits with 31 as
the stack pointer, for post-index (`if !postindex then address = AddressAdd(…)`,
`ldr_imm_gen.xml:391-393`, and the same lines of `ldrb_imm.xml` and `str_imm_gen.xml`), and
the base plus `Spec.indexOffset bytes index` otherwise. `bytes` is the number of bytes of
the access: 1 for LDRB, `w.bits / 8` for LDR and STR. It is the address in the premise of
the rule of `ExecRel` for the form, written as one expression, so that the statements about
`dataFault` in `Silmaril.Machine.AArch64.Rel.Thms` need not name the three forms. The rules
themselves do not use it. -/
def Spec.accessAddress (m : MState) (rn : Reg) (bytes : Nat) (index : IndexMode) : BitVec 64 :=
  match index with
  | .postIndex _ => m.core.readXSP .w64 rn
  | _ => m.core.readXSP .w64 rn + Spec.indexOffset bytes index

/-- `op.AccessFails m rt rn index`: the access of the load or store `op` with the registers
`rt` and `rn` and the form `index` fails in the state `m`. It is the premise of the
`…Fault` rule of `ExecRel` for that instruction and form:

* `.ldrb`: the read of one byte at the address fails (`loadByte`);
* `.ldr w`: the read of `w.bits / 8` bytes at the address fails (`load`);
* `.str w`: the write of the `w.bits / 8` bytes of register `rt`, read with 31 as the zero
  register, at the address fails (`store`).

The address is `Spec.accessAddress`. A read fails when a byte lies in no region, in a
region without read permission, or has no stored value; a write fails when a byte lies in
no region or in a region without write permission. Either also fails when the bytes would
pass `2^64`: that is a chosen behaviour, one of those Arm permits where it leaves the
address of such bytes UNKNOWN (Arm ARM D7.2.1, p. D7-7640; K1.2.9, p. K1-16818). An
address that is not a multiple of the size is no cause. `ExecRel.dataFault_iff` of
`Silmaril.Machine.AArch64.Rel.Thms` says that the rules allow `dataFault` for a load or a
store exactly when this holds. -/
def LoadStoreOp.AccessFails (op : LoadStoreOp) (m : MState) (rt rn : Reg) (index : IndexMode) :
    Prop :=
  match op with
  | .ldrb => loadByte m.memory (Spec.accessAddress m rn 1 index) = none
  | .ldr w => load m.memory (Spec.accessAddress m rn (w.bits / 8) index) (w.bits / 8) = none
  | .str w => store m.memory (Spec.accessAddress m rn (w.bits / 8) index) (w.bits / 8)
      (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) = none

/-- `Step m o`: one whole step of the machine in the state `m` ends with the outcome `o`.
Five rules, one for each way a step can end: no word is fetched, the word is not decoded,
the PC is the last instruction address, the instruction is a load or a store through a
misaligned stack pointer, or the decoded instruction is executed by a rule of `ExecRel`.

The rules use `fetch`, `decode`, `lastInstrAddress`, `Instr.checksSPAlignment` and
`ExecRel`. They are not defined by calling the runner. The Arm lines are quoted in the
module documentation, section "A whole step: `Step`". -/
inductive Step : MState → Outcome → Prop where
  /-- The fetch at the PC fails: the outcome is `fetchFault`. `fetch` fails when PC bits
  `[1:0]` are not `00` (`AArch64_CheckPCAlignment`, `shared_pseudocode.xml:11346-11353`;
  R_QCCWG and R_SJLDM, Arm ARM D1.4.10.1, p. D1-7258), or when the read of four bytes at the
  PC, little-endian and with execute permission, fails (Arm ARM B2.9.2, p. B2-316;
  `shared_pseudocode.xml:26476-26488`). Arm has two exceptions here, the PC Alignment
  exception and the Instruction Abort, and checks the alignment first (Arm ARM D1.4.5.6,
  R_ZFGJP, pp. D1-7230 to D1-7231: priority 6 before priority 8). The model merges them
  into `fetchFault`, so this rule does not show which of the two it was. -/
  | fetchFails {m : MState} (failed : fetch m.memory m.core.pc = none) : Step m .fetchFault
  /-- A word is fetched and `decode` gives `none` for it: the outcome is `unsupported word`,
  and the model makes no claim about the step. "An attempt to execute an unallocated
  instruction is UNDEFINED, unless the behavior is otherwise defined in this Manual." (Arm
  ARM C1.1, p. C1-347.) `decode` also gives `none` for allocated instructions outside the
  modelled slice, so `unsupported` is wider than UNDEFINED and is no claim about
  hardware. -/
  | decodeRejects {m : MState} {word : BitVec 32}
      (fetched : fetch m.memory m.core.pc = some word) (rejected : decode word = none) :
      Step m (.unsupported word)
  /-- A word is fetched and the PC is `lastInstrAddress` (`0xFFFF_FFFF_FFFF_FFFC`): the
  outcome is `unsupported word`. "If the address calculation performed after executing an
  instruction overflows 0xFFFF_FFFF_FFFF_FFFF, the program counter becomes UNKNOWN." (Arm
  ARM D7.2.1, p. D7-7640.) The model makes no claim there, which is wider than what Arm
  leaves open (see "The last instruction address" in `Silmaril.Machine.AArch64.Step.Defs`).

  The rule has no premise about `decode`, on purpose: at this PC a fetched word gives
  `unsupported word` whether or not it decodes. When the word does not decode,
  `decodeRejects` applies as well, and the two rules give the same outcome. -/
  | lastAddress {m : MState} {word : BitVec 32}
      (fetched : fetch m.memory m.core.pc = some word) (last : m.core.pc = lastInstrAddress) :
      Step m (.unsupported word)
  /-- A word is fetched, it decodes to an instruction that calls `CheckSPAlignment()`
  (`Instr.checksSPAlignment`: a load or a store whose base register is 31,
  `ldrb_imm.xml:309-311`, `ldr_imm_gen.xml:384-386`, `str_imm_gen.xml:377-379`), and the
  stack pointer is not a multiple of 16: the outcome is `unsupported word`.
  `CheckSPAlignment` (`shared_pseudocode.xml:16622-16637`) faults if
  `stack_align_check && sp != AlignDownSize(sp, 16)`, where at EL0 `stack_align_check` is
  the bit `SCTLR_EL1.SA0`, whose reset value is UNKNOWN (Arm ARM D24.2.174, p. D24-9716).
  There is "a misaligned SP" (R_RDMXG, Arm ARM D1.4.10.2, p. D1-7259), and the model makes
  no claim about the load or the store. That is wider than what Arm leaves open: with
  SA0 = 0 the access is defined.

  The rule has no premise about the access, on purpose: the SP alignment fault (priority
  42 of R_ZFGJP, Arm ARM D1.4.5.6, p. D1-7236) comes before the Data Abort (priority 45),
  so the outcome is not `dataFault` when the bytes cannot be read or written. It has no
  premise about the PC either: at `lastInstrAddress` the rule `lastAddress` applies as
  well, and the two give the same outcome. -/
  | spMisaligned {m : MState} {word : BitVec 32} {instr : Instr}
      (fetched : fetch m.memory m.core.pc = some word) (decoded : decode word = some instr)
      (checks : instr.checksSPAlignment = true) (misaligned : m.core.sp.toNat % 16 ≠ 0) :
      Step m (.unsupported word)
  /-- A word is fetched, it decodes to `instr`, the PC is not `lastInstrAddress`, and the
  stack pointer is a multiple of 16 if `instr` calls `CheckSPAlignment()`: the outcome is
  the one that a rule of `ExecRel` gives for `instr` in the same state. That is the
  Operation section of the instruction's Arm page, and then the PC; the Arm lines are at
  the rules of `ExecRel`. This rule adds no instruction behaviour.

  The last premise, `spAligned`, is about loads and stores whose base register is 31 only;
  for every other instruction it holds with no proof. It is the other side of
  `spMisaligned`: with the two, a load or a store through the stack pointer is executed
  exactly when the stack pointer is aligned. -/
  | executes {m : MState} {word : BitVec 32} {instr : Instr} {o : Outcome}
      (fetched : fetch m.memory m.core.pc = some word) (decoded : decode word = some instr)
      (notLast : m.core.pc ≠ lastInstrAddress) (rule : ExecRel instr m o)
      (spAligned : instr.checksSPAlignment = true → m.core.sp.toNat % 16 = 0) : Step m o

end Silmaril.Machine.AArch64
