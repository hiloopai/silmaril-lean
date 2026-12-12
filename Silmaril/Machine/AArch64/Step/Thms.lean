module

public import Silmaril.Machine.AArch64.Step.Defs
public import Silmaril.Machine.AArch64.Memory.Image.Thms
public import Silmaril.Machine.AArch64.Flags.Thms
import Silmaril.Proofs.Machine.AArch64.Step.AddSubImm
import Silmaril.Proofs.Machine.AArch64.Step.BranchOffset
import Silmaril.Proofs.Machine.AArch64.Step.FetchFault
import Silmaril.Proofs.Machine.AArch64.Step.LastAddress
import Silmaril.Proofs.Machine.AArch64.Step.LoadStore
import Silmaril.Proofs.Machine.AArch64.Step.MoveWide
import Silmaril.Proofs.Machine.AArch64.Step.Retired

/-!
# AArch64 step: when a fetch fails, how a step ends, and what each instruction does

Statements about `Silmaril.Machine.AArch64.Step.Defs`. Worked examples are in
`Silmaril.Machine.AArch64.Step.Examples.Thms`.

* **PC alignment.** `pcAligned_iff`: the test on PC bits `[1:0]`, which is how Arm states
  the rule, is the same as "the PC is a multiple of 4".
* **Fetch.** `fetch_eq_some_iff`: a fetch gives a word exactly when the PC is aligned and
  `fetchWord` gives that word. `fetch_eq_none_iff`: it fails exactly when the PC is
  misaligned or `fetchWord` fails. `fetch_eq_none_of_misaligned`,
  `fetch_eq_none_of_not_executable`: the two causes, one at a time.
  `fetch_eq_none_iff_of_wellFormed`: in a well-formed memory these are the only causes.
* **Fetch from an image.** `Image.fetch_memory`: a fetch from `Image.memory regions image`
  in list form. It is a member of the simp set `aarch64_image`, so the recipe
  `simp only [aarch64_image]` then `decide` of
  `Silmaril.Machine.AArch64.Memory.Image.Thms` checks a concrete `fetch` too.
* **The last instruction address.** `lastInstrAddress_add_four`: there `PC + 4`, added on
  64 bits, is 0. `add_four_overflows_iff`: among the aligned addresses it is the only one
  at which `PC + 4` passes the top of the address space.
* **How a step ends.** `MState.step_fetchFault`, `MState.step_fetchFault_of_misaligned`,
  `MState.step_fetchFault_of_not_executable`: a failed fetch gives `fetchFault`.
  `MState.step_unsupported_of_decode_none`, `MState.step_unsupported_of_last_address`,
  `MState.step_unsupported_of_sp_misaligned`: the three cases of `unsupported`.
  `MState.step_of_fetch_decode`: otherwise a step is `Instr.exec` of the decoded
  instruction; "otherwise" includes that SP bits `[3:0]` are `0000` if the instruction is a
  load or a store with the stack pointer as its base. `MState.step_eq_fetchFault_iff`: a
  step gives `fetchFault` exactly when the fetch fails; `Instr.exec_ne_fetchFault`: no
  instruction gives it by itself. `MState.step_eq_retired_iff`: a step retires exactly when
  a word is fetched and decoded away from `lastInstrAddress`, the stack pointer is aligned
  if the instruction is such a load or store, and `Instr.exec` retires.
  `MState.stepOpt_eq_some_iff`: `stepOpt` is the `retired` case of `step`.
* **The branch offset.** `branchOffset_eq_spec`: the offset of B.cond, CBZ and CBNZ
  computed with bits, `SignExtend{}(imm19::'00')`, is the whole-number offset `4 * imm19`.
  `Spec.branchOffset_toInt`: as a signed number that offset is `imm19`, read as a signed
  number, times 4; nothing wraps.
* **Bits and whole numbers for CBZ, CBNZ, MOVZ, the loads and stores, ADD (immediate) and
  the SP guard.** `isZero_iff`: the zero test of CBZ and CBNZ on bits is the test that the
  register, as a number, is 0. `moveWideValue_eq_spec`: the value of MOVZ computed by a
  shift is `imm16` times `2 ^ (16 * hw)`; `Spec.moveWideValue_toNat`: for a decoded MOVZ
  that product does not wrap. `IndexMode.offset_eq_spec`: the three offsets of a load or a
  store computed by `ZeroExtend`, a shift by the scale, and `SignExtend` are the numbers
  `2 ^ scale * imm12` and `imm9`, the latter signed. `LoadStoreOp.two_pow_scale_ldrb`,
  `LoadStoreOp.two_pow_scale_ldr`, `LoadStoreOp.two_pow_scale_str`: `2 ^ scale` is the
  number of bytes of the access, 1 for LDRB and the data size divided by 8 for LDR and STR.
  `ldr_offset_eq_spec`, `str_offset_eq_spec`: so the shifted `imm12` of LDR and STR is the
  byte count times `imm12`. `loadWidth_eq`, `storeWidth_eq`: the runner's read and write of
  4 or 8 bytes are `load` and `store` of `w.bits / 8` bytes, with the value carried through
  its number; `loadWidth_w32`, `loadWidth_w64`, `storeWidth_w32`, `storeWidth_w64`: each
  width by itself. `zeroExtend_byte_eq`: the zero-extended byte is the byte as a number.
  `spAligned_iff`: SP bits `[3:0]` are `0000` exactly when SP is a multiple of 16.
  `Instr.checksSPAlignment_loadStoreImm`: a load or a store calls `CheckSPAlignment()`
  exactly when its base register is 31. `Instr.checksSPAlignment_eq_true_iff`: no other
  instruction calls it. `addSubImmValue_eq_spec`: the immediate of ADD (immediate) computed
  by concatenation and `ZeroExtend` is the number `imm12`, times 4096 with `LSL #12`;
  `Spec.addSubImmValue_toNat`: that number does not wrap.
* **What each instruction does.** `Instr.exec_add`, `Instr.exec_adds`, `Instr.exec_sub`,
  `Instr.exec_subs`, `Instr.exec_orr`, `Instr.exec_csel`, `Instr.exec_csinv`,
  `Instr.exec_bCond`, `Instr.exec_ret`, `Instr.exec_cbz`, `Instr.exec_cbnz`,
  `Instr.exec_movz`, `Instr.exec_nop`, `Instr.exec_ldrb_offset`, `Instr.exec_ldrb_pre`,
  `Instr.exec_ldrb_post`, `Instr.exec_brk`, `Instr.exec_addImm`, `Instr.exec_ldr_offset`,
  `Instr.exec_ldr_pre`, `Instr.exec_ldr_post`, `Instr.exec_str_offset`,
  `Instr.exec_str_pre`, `Instr.exec_str_post`: the outcome of each of the eighteen
  instructions, written out, LDRB, LDR and STR in their three forms; the equations of LDR
  and STR are stated once for both data sizes. Each of these holds by `rfl`, but
  `Instr.exec_ldrb_offset`: the runner shifts the offset of LDRB by its scale, 0, and the
  equation states it without the shift. The nine for LDRB, LDR and STR have a `match` on
  the load or the store; `Instr.exec_ldrb_offset_of_load`,
  `Instr.exec_ldrb_offset_of_fault`, `Instr.exec_ldrb_pre_of_load`,
  `Instr.exec_ldrb_pre_of_fault`, `Instr.exec_ldrb_post_of_load`,
  `Instr.exec_ldrb_post_of_fault`, the six `Instr.exec_ldr_…_of_load` and `…_of_fault`, and
  the six `Instr.exec_str_…_of_store` and `…_of_fault` are the two branches of each, under
  a hypothesis about the load or the store, and are proved by rewriting with it. They are
  statements about `Instr.exec` at every PC and at every SP. At `lastInstrAddress` the
  thirteen that advance the PC by 4 (ADD, ADDS, SUB, SUBS, ORR, CSEL, CSINV, MOVZ, NOP, ADD
  (immediate), an LDRB or LDR whose load succeeds, and an STR whose store succeeds), and a
  B.cond, CBZ or CBNZ whose branch is not taken, give PC 0, where Arm's PC is UNKNOWN, and
  a BRK gives `trapped`; `MState.step` does not call `exec` there. For an LDRB, LDR or STR
  with base register 31 they hold whether or not SP is aligned; `MState.step` does not call
  `exec` when it is not. `Instr.exec_add_eq`, `Instr.exec_sub_eq`, `Instr.exec_addImm_eq`:
  ADD, SUB and ADD (immediate) with the result written as `+` and `-` on bit vectors, the
  wrapped sum and difference. `Instr.exec_mov`: ORR with the zero register as the first
  operand and `LSL #0`, the alias MOV (register), copies `Rm`.
* **Shift.** `shiftReg_lsl`, `shiftReg_lsr`, `shiftReg_asr`, `shiftReg_ror`: the four
  cases of Arm's `ShiftReg`. `shiftReg_lsl_zero`: `LSL #0`, the form without a shift, is
  the register.

There is no statement that characterises `unsupported`: an instruction added later can add
a case to it. And there is none that holds for every instruction of the slice. "The PC
advances by 4" fails for RET, for a branch that is taken and for BRK. "Memory is unchanged"
fails for STR; it holds for every instruction but STR, which is `ExecRel.memory_unchanged`
and `Step.memory_unchanged` of `Silmaril.Machine.AArch64.Rel.Thms`, stated there for the
rules.

This module imports `Silmaril.Machine.AArch64.Memory.Image.Thms` for the attribute
`aarch64_image` and `Image.fetchWord_memory`; the statements about `fetchWord` come with
it. The longer proofs are in `Silmaril.Proofs.Machine.AArch64.Step.AddSubImm`,
`…Step.BranchOffset`, `…Step.FetchFault`, `…Step.LastAddress`, `…Step.LoadStore`,
`…Step.MoveWide` and `…Step.Retired`.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

open Silmaril.Process (Memory Region)

/-! ## PC alignment -/

/-- PC bits `[1:0]` are `00` (Arm's test, R_QCCWG and `AArch64_CheckPCAlignment`) exactly
when the PC is a multiple of 4. -/
theorem pcAligned_iff (pc : BitVec 64) : pc.extractLsb' 0 2 = 0b00#2 ↔ pc.toNat % 4 = 0 := by
  rw [← BitVec.toNat_inj]
  simp

/-! ## Fetch -/

/-- A fetch gives `word` exactly when the PC is aligned and the four bytes at the PC, read
with execute permission, are `word`. -/
theorem fetch_eq_some_iff {memory : Memory} {pc : BitVec 64} {word : BitVec 32} :
    fetch memory pc = some word ↔
      pc.extractLsb' 0 2 = 0b00#2 ∧ fetchWord memory pc = some word := by
  unfold fetch
  split <;> simp [*]

/-- A fetch fails exactly when the PC is misaligned or the four-byte read with execute
permission fails. `fetchWord_eq_none_iff_bytes` says when the read fails. -/
theorem fetch_eq_none_iff {memory : Memory} {pc : BitVec 64} :
    fetch memory pc = none ↔ pc.extractLsb' 0 2 ≠ 0b00#2 ∨ fetchWord memory pc = none := by
  unfold fetch
  split <;> simp [*]

/-- A fetch at a misaligned PC fails, whatever the memory holds there. -/
theorem fetch_eq_none_of_misaligned {memory : Memory} {pc : BitVec 64}
    (misaligned : pc.extractLsb' 0 2 ≠ 0b00#2) : fetch memory pc = none :=
  fetch_eq_none_iff.mpr (.inl misaligned)

/-- A fetch fails if the four bytes at the PC may not be executed.

The hypothesis covers both "no region" and "a region without execute permission":
`memory.Permitted .execute pc.toNat 4` needs each of the four bytes to lie below `2^64` and
in a region that allows execution. Read permission does not occur in it: a fetch needs
execute permission only, and bytes that may be read but not executed cannot be fetched. -/
theorem fetch_eq_none_of_not_executable {memory : Memory} {pc : BitVec 64}
    (denied : ¬ memory.Permitted .execute pc.toNat 4) : fetch memory pc = none :=
  fetch_eq_none_iff.mpr (.inr (fetchWord_eq_none_iff_bytes.mpr (.inl denied)))

/-- In a well-formed memory, a fetch fails exactly when the PC is misaligned or the four
bytes at the PC may not be executed. This is the exact form.

Without well-formedness there is a third cause: a byte that a region maps as executable
but that has no stored value (`fetchWord_eq_none_iff_bytes`; see "A mapped byte with no
stored value makes a read fail" in `Silmaril.Machine.AArch64.Memory.Defs`).
`Memory.WellFormed` excludes it. -/
theorem fetch_eq_none_iff_of_wellFormed {memory : Memory} {pageSize : Nat}
    (wellFormed : memory.WellFormed pageSize) {pc : BitVec 64} :
    fetch memory pc = none ↔
      pc.extractLsb' 0 2 ≠ 0b00#2 ∨ ¬ memory.Permitted .execute pc.toNat 4 := by
  rw [fetch_eq_none_iff, fetchWord_eq_none_iff_of_wellFormed wellFormed]

/-! ## Fetch from an image -/

/-- A fetch from an image-backed memory, in list form: the alignment test, then four bytes
with execute permission by list lookup. A member of the simp set `aarch64_image`, so
`simp only [aarch64_image]` then `decide` checks a concrete `fetch`. -/
@[aarch64_image]
theorem Image.fetch_memory (regions : List Region) (image : Image) (pc : BitVec 64) :
    fetch (Image.memory regions image) pc =
      if pc.extractLsb' 0 2 = 0b00#2 then Image.checkedRead regions image .execute pc 4
      else none := by
  rw [fetch, Image.fetchWord_memory]

/-! ## The last instruction address -/

/-- At `lastInstrAddress`, `PC + 4` added on 64 bits is 0: the address calculation after
the instruction has passed `0xFFFF_FFFF_FFFF_FFFF`, where Arm's PC "becomes UNKNOWN" (Arm
ARM D7.2.1, p. D7-7640). -/
theorem lastInstrAddress_add_four : lastInstrAddress + 4 = 0#64 := by decide

/-- For an aligned PC, `PC + 4` passes the top of the address space exactly at
`lastInstrAddress`. This is why `MState.step` singles out that one address
(`MState.step_unsupported_of_last_address`). -/
theorem add_four_overflows_iff {pc : BitVec 64} (aligned : pc.toNat % 4 = 0) :
    2 ^ 64 ≤ pc.toNat + 4 ↔ pc = lastInstrAddress :=
  Silmaril.Proofs.Machine.AArch64.Step.add_four_overflows_iff aligned

/-! ## How a step ends -/

namespace MState

/-- A step whose fetch fails gives `fetchFault`. -/
theorem step_fetchFault {m : MState} (h : fetch m.memory m.core.pc = none) :
    m.step = .fetchFault := by
  simp [MState.step, h]

/-- A step at a misaligned PC gives `fetchFault` (Arm: PC Alignment exception, R_SJLDM),
whatever the memory holds there. -/
theorem step_fetchFault_of_misaligned {m : MState}
    (misaligned : m.core.pc.extractLsb' 0 2 ≠ 0b00#2) : m.step = .fetchFault :=
  step_fetchFault (fetch_eq_none_of_misaligned misaligned)

/-- A step whose four bytes at the PC may not be executed gives `fetchFault` (Arm:
Instruction Abort when the PC is aligned; at a misaligned PC the PC Alignment exception
comes first). As in `fetch_eq_none_of_not_executable`, this covers both "no region"
and "a region without execute permission", and read permission does not occur. -/
theorem step_fetchFault_of_not_executable {m : MState}
    (denied : ¬ m.memory.Permitted .execute m.core.pc.toNat 4) : m.step = .fetchFault :=
  step_fetchFault (fetch_eq_none_of_not_executable denied)

/-- A step that fetches a word `decode` does not decode gives `unsupported word`: the model
makes no claim. This is not a claim that hardware raises an Undefined Instruction
exception for the word. -/
theorem step_unsupported_of_decode_none {m : MState} {word : BitVec 32}
    (fetched : fetch m.memory m.core.pc = some word) (undecoded : decode word = none) :
    m.step = .unsupported word := by
  simp [MState.step, fetched, undecoded]

/-- A step at `lastInstrAddress` (`0xFFFF_FFFF_FFFF_FFFC`) whose fetch succeeds gives
`unsupported word`, whatever the word is.

"If the address calculation performed after executing an instruction overflows
0xFFFF_FFFF_FFFF_FFFF, the program counter becomes UNKNOWN." (Arm ARM D7.2.1, p. D7-7640.)
At this PC the calculation `PC + 4` overflows, so the model makes no claim about the step.
This holds for RET as well, which sets the PC itself: `unsupported` is wider than what Arm
leaves open (see "The last instruction address" in `Silmaril.Machine.AArch64.Step.Defs`). -/
theorem step_unsupported_of_last_address {m : MState} {word : BitVec 32}
    (fetched : fetch m.memory m.core.pc = some word) (last : m.core.pc = lastInstrAddress) :
    m.step = .unsupported word := by
  simp only [MState.step, fetched]
  split <;> simp [last]

/-- A step that fetches a word which decodes to an instruction that calls
`CheckSPAlignment()` (a load or a store whose base register is 31,
`Instr.checksSPAlignment`), while SP bits `[3:0]` are not `0000`, gives `unsupported word`:
the model makes no claim.

R_RDMXG: "When the SP is used as the base address of a calculation, regardless of any
offset applied by the instruction, if bits [3:0] of the SP are not 0b0000, there is a
misaligned SP." (Arm ARM D1.4.10.2, p. D1-7259.) Whether Arm then takes an SP Alignment
exception depends on `SCTLR_EL1.SA0`, whose reset value is UNKNOWN (Arm ARM D24.2.174,
p. D24-9716). With SA0 = 0 the load or store is defined, so `unsupported` is wider than
what Arm leaves open (see "A misaligned stack pointer" in
`Silmaril.Machine.AArch64.Step.Defs`).

There is no premise about the PC: at `lastInstrAddress` the outcome is `unsupported word`
as well. There is none about the access either: the outcome is `unsupported`, not
`dataFault`, also when the bytes could not be read or written. -/
theorem step_unsupported_of_sp_misaligned {m : MState} {word : BitVec 32} {instr : Instr}
    (fetched : fetch m.memory m.core.pc = some word) (decoded : decode word = some instr)
    (checks : instr.checksSPAlignment = true)
    (misaligned : m.core.sp.extractLsb' 0 4 ≠ 0b0000#4) : m.step = .unsupported word := by
  simp only [MState.step, fetched, decoded]
  split <;> simp [checks, misaligned]

/-- A step that fetches `word`, decodes it to `instr`, is not at `lastInstrAddress`, and
has SP bits `[3:0]` equal to `0000` if `instr` calls `CheckSPAlignment()`, is `instr.exec`.

The last hypothesis is about loads and stores whose base register is 31 only. For every
other instruction `instr.checksSPAlignment` is `false`, and the hypothesis holds with no
proof: `nofun`. -/
theorem step_of_fetch_decode {m : MState} {word : BitVec 32} {instr : Instr}
    (fetched : fetch m.memory m.core.pc = some word) (decoded : decode word = some instr)
    (notLast : m.core.pc ≠ lastInstrAddress)
    (spAligned : instr.checksSPAlignment = true → m.core.sp.extractLsb' 0 4 = 0b0000#4) :
    m.step = instr.exec m := by
  simp only [MState.step, fetched, decoded, notLast, ite_false]
  exact ite_eq_right fun h => absurd (spAligned h.1) h.2

/-- A step gives `fetchFault` exactly when the fetch fails: the PC is misaligned or
`fetchWord` fails (`fetch_eq_none_iff`). No instruction gives `fetchFault` by itself. -/
theorem step_eq_fetchFault_iff {m : MState} :
    m.step = .fetchFault ↔ fetch m.memory m.core.pc = none :=
  Silmaril.Proofs.Machine.AArch64.Step.step_eq_fetchFault_iff

/-- A step retires with `next` exactly when it fetches a word, decodes it to an
instruction, is not at `lastInstrAddress`, has SP bits `[3:0]` equal to `0000` if the
instruction calls `CheckSPAlignment()`, and `Instr.exec` of that instruction retires with
`next`. This takes a retired step back to the instruction that was executed. -/
theorem step_eq_retired_iff {m next : MState} :
    m.step = .retired next ↔
      ∃ word instr, fetch m.memory m.core.pc = some word ∧ decode word = some instr ∧
        m.core.pc ≠ lastInstrAddress ∧
        (instr.checksSPAlignment = true → m.core.sp.extractLsb' 0 4 = 0b0000#4) ∧
        instr.exec m = .retired next :=
  Silmaril.Proofs.Machine.AArch64.Step.step_eq_retired_iff

/-- `stepOpt` gives `some next` exactly when the step is `retired next`. -/
theorem stepOpt_eq_some_iff {m next : MState} :
    m.stepOpt = some next ↔ m.step = .retired next := by
  cases h : m.step <;> simp [MState.stepOpt, h]

end MState

/-! ## The branch offset -/

/-- The two forms of the offset of B.cond are equal: the Decode line
`SignExtend{}(imm19::'00')` (`b_cond.xml:68`), computed with bits, and the page's sentence
"encoded as "imm19" times 4" (`b_cond.xml:160`), computed on whole numbers with `imm19`
read as a signed number. The runner uses the first and the rules use the second. CBZ and
CBNZ have the same Decode line (`cbz.xml:87`, `cbnz.xml:87`) and the same sentence
(`cbz.xml:104`, `cbnz.xml:104`), and use the same two forms. -/
theorem branchOffset_eq_spec (imm19 : BitVec 19) :
    branchOffset imm19 = Spec.branchOffset imm19 :=
  Silmaril.Proofs.Machine.AArch64.Step.branchOffset_eq_spec imm19

/-- As a signed number, the whole-number offset of B.cond is `imm19`, read as a signed
number, times 4. The 64-bit vector holds the product without wrapping: it lies between
`-2^20` and `2^20 - 4`. -/
theorem Spec.branchOffset_toInt (imm19 : BitVec 19) :
    (Spec.branchOffset imm19).toInt = 4 * imm19.toInt :=
  Silmaril.Proofs.Machine.AArch64.Step.spec_branchOffset_toInt imm19

/-! ## Bits and whole numbers for CBZ, CBNZ, MOVZ, the loads and stores, ADD (immediate) and
the SP guard

Each pair is one piece of an instruction that the runner computes with bits, as the
pseudocode does, and that the rules of `Silmaril.Machine.AArch64.Rel.Defs` state on whole
numbers, as the page's text does. -/

/-- The zero test of CBZ and CBNZ, `IsZero(operand1)` (`cbz.xml:121`, `cbnz.xml:121`): the
vector equals the zero vector exactly when it is the number 0. The runner uses the first
and the rules use the second. -/
theorem isZero_iff {n : Nat} (x : BitVec n) : (x == 0#n) = true ↔ x.toNat = 0 := by
  rw [beq_iff_eq, ← BitVec.toNat_inj]
  simp

/-- The two forms of the value of MOVZ are equal: the Operation lines
`result = Zeros{}; result[pos+15:pos] = imm` with `pos = UInt(hw) << 4` (`movz.xml:102`,
`:151-153`), computed by a shift, and the page's text for the operands (`movz.xml:119`,
`:127`, `:135`), the number `imm16` times `2 ^ (16 * hw)` modulo `2 ^ datasize`. This
holds at both data sizes and for every `hw`, also for the 32-bit values with `hw` of 2 or
more that `decode` never gives: both forms are 0 there. The runner uses the first and the
rules use the second. -/
theorem moveWideValue_eq_spec (w : Width) (imm16 : BitVec 16) (hw : BitVec 2) :
    moveWideValue w imm16 hw = Spec.moveWideValue w imm16 hw :=
  Silmaril.Proofs.Machine.AArch64.Step.moveWideValue_eq_spec w imm16 hw

/-- As a number, the whole-number value of MOVZ is `imm16` times `2 ^ (16 * hw)`, where
the sixteen bits lie inside the data size: nothing wraps. The hypothesis holds for every
MOVZ that `decode` gives (`decode_moveWide_wellFormed` of
`Silmaril.Machine.AArch64.Decode.Thms`: at 32 bits `hw` is below 2; at 64 bits `hw` is at
most 3). -/
theorem Spec.moveWideValue_toNat (w : Width) (imm16 : BitVec 16) (hw : BitVec 2)
    (fits : 16 * hw.toNat + 16 ≤ w.bits) :
    (Spec.moveWideValue w imm16 hw).toNat = imm16.toNat * 2 ^ (16 * hw.toNat) :=
  Silmaril.Proofs.Machine.AArch64.Step.spec_moveWideValue_toNat w imm16 hw fits

/-- The two forms of the offset of a load or a store are equal, for each of the three
forms and every scale: the Decode lines `LSL(ZeroExtend{64}(imm12), scale)` and
`SignExtend{}(imm9)` (`ldr_imm_gen.xml:300`, `:218`, `:129`; `str_imm_gen.xml:294`, `:212`,
`:123`; for LDRB with the scale 0, `ldrb_imm.xml:243`, `:180`, `:110`), computed with bits,
and the pages' text for the operands (`ldrb_imm.xml:276`, `:268`; `ldr_imm_gen.xml:341`,
`:349`, `:325`), the natural number `2 ^ scale * imm12` and the signed number `imm9` as
64-bit vectors. `2 ^ scale` is the number of bytes of the access
(`LoadStoreOp.two_pow_scale_ldrb`, `LoadStoreOp.two_pow_scale_ldr`,
`LoadStoreOp.two_pow_scale_str`). The runner uses the first and the rules use the
second. -/
theorem IndexMode.offset_eq_spec (index : IndexMode) (scale : Nat) :
    index.offset scale = Spec.indexOffset (2 ^ scale) index :=
  Silmaril.Proofs.Machine.AArch64.Step.indexMode_offset_eq_spec index scale

/-- The scale of LDRB is 0, and `2 ^ 0` is one byte. -/
theorem LoadStoreOp.two_pow_scale_ldrb : 2 ^ LoadStoreOp.ldrb.scale = 1 := rfl

/-- For LDR, `2 ^ scale` is the data size in bytes: `datasize = 8 << scale`
(`ldr_imm_gen.xml:358`) and `bytes = size DIV 8` (`shared_pseudocode.xml:16659`). That is 4
at 32 bits and 8 at 64 bits. -/
theorem LoadStoreOp.two_pow_scale_ldr (w : Width) : 2 ^ (LoadStoreOp.ldr w).scale = w.bits / 8 := by
  cases w <;> rfl

/-- For STR, `2 ^ scale` is the data size in bytes, as for LDR (`str_imm_gen.xml:352`). -/
theorem LoadStoreOp.two_pow_scale_str (w : Width) : 2 ^ (LoadStoreOp.str w).scale = w.bits / 8 := by
  cases w <;> rfl

/-- The two forms of the unsigned offset of LDR are equal: `imm12` zero-extended and shifted
left by the scale (`ldr_imm_gen.xml:300`), and the number of bytes of the access times
`imm12` (`ldr_imm_gen.xml:341`, `:349`): 4 times `imm12` at 32 bits and 8 times at 64 bits.
The runner uses the first and the rules use the second. -/
theorem ldr_offset_eq_spec (w : Width) (imm12 : BitVec 12) :
    imm12.setWidth 64 <<< (LoadStoreOp.ldr w).scale =
      BitVec.ofNat 64 (w.bits / 8 * imm12.toNat) := by
  rw [← LoadStoreOp.two_pow_scale_ldr]
  exact IndexMode.offset_eq_spec (.unsignedOffset imm12) _

/-- The two forms of the unsigned offset of STR are equal, as for LDR
(`str_imm_gen.xml:294`). -/
theorem str_offset_eq_spec (w : Width) (imm12 : BitVec 12) :
    imm12.setWidth 64 <<< (LoadStoreOp.str w).scale =
      BitVec.ofNat 64 (w.bits / 8 * imm12.toNat) := by
  rw [← LoadStoreOp.two_pow_scale_str]
  exact IndexMode.offset_eq_spec (.unsignedOffset imm12) _

/-- The two forms of the read of an LDR are equal: the runner's `loadWidth`, which reads 4
bytes at 32 bits and 8 bytes at 64 bits, and `load` of `w.bits / 8` bytes, Arm's
`bytes = size DIV 8` (`shared_pseudocode.xml:16659`), with the value carried over as a
number. A value of 4 or 8 bytes is below `2 ^ w.bits`, so the number is the same value.
The runner uses the first and the rules use the second. -/
theorem loadWidth_eq (memory : Memory) (address : BitVec 64) (w : Width) :
    loadWidth memory address w =
      (load memory address (w.bits / 8)).map fun value => BitVec.ofNat w.bits value.toNat :=
  Silmaril.Proofs.Machine.AArch64.Step.loadWidth_eq memory address w

/-- The two forms of the write of an STR are equal: the runner's `storeWidth`, which writes
4 bytes at 32 bits and 8 bytes at 64 bits, and `store` of `w.bits / 8` bytes of the value
carried over as a number. The runner uses the first and the rules use the second. -/
theorem storeWidth_eq (memory : Memory) (address : BitVec 64) (w : Width)
    (value : BitVec w.bits) :
    storeWidth memory address w value =
      store memory address (w.bits / 8) (BitVec.ofNat (8 * (w.bits / 8)) value.toNat) :=
  Silmaril.Proofs.Machine.AArch64.Step.storeWidth_eq memory address w value

/-- At 32 bits the read of an LDR is `load` of four bytes. -/
theorem loadWidth_w32 (memory : Memory) (address : BitVec 64) :
    loadWidth memory address .w32 = load memory address 4 := rfl

/-- At 64 bits the read of an LDR is `load` of eight bytes. -/
theorem loadWidth_w64 (memory : Memory) (address : BitVec 64) :
    loadWidth memory address .w64 = load memory address 8 := rfl

/-- At 32 bits the write of an STR is `store` of four bytes. -/
theorem storeWidth_w32 (memory : Memory) (address : BitVec 64) (value : BitVec 32) :
    storeWidth memory address .w32 value = store memory address 4 value := rfl

/-- At 64 bits the write of an STR is `store` of eight bytes. -/
theorem storeWidth_w64 (memory : Memory) (address : BitVec 64) (value : BitVec 64) :
    storeWidth memory address .w64 value = store memory address 8 value := rfl

/-- `ZeroExtend{32}(data)` of the loaded byte (`ldrb_imm.xml:321`): the byte zero-extended
to 32 bits is the 32-bit vector of the byte as a number, which is below 256. The runner
uses the first and the rules use the second. -/
theorem zeroExtend_byte_eq (byte : BitVec 8) :
    byte.setWidth 32 = BitVec.ofNat 32 byte.toNat := by
  simp

/-- SP bits `[3:0]` are `0000` (R_RDMXG, Arm ARM D1.4.10.2, p. D1-7259) exactly when SP is
a multiple of 16 (`sp != AlignDownSize(sp, 16)` in `CheckSPAlignment`,
`shared_pseudocode.xml:16632`). The runner tests the first and the rules of `Step` state
the second. -/
theorem spAligned_iff (sp : BitVec 64) :
    sp.extractLsb' 0 4 = 0b0000#4 ↔ sp.toNat % 16 = 0 := by
  rw [← BitVec.toNat_inj]
  simp

/-- A load or a store calls `CheckSPAlignment()` exactly when its base register is 31
(`ldrb_imm.xml:309-311`, `ldr_imm_gen.xml:384-386`, `str_imm_gen.xml:377-379`), whatever
the instruction, its register `rt` and its form are. -/
theorem Instr.checksSPAlignment_loadStoreImm (op : LoadStoreOp) (rt rn : Reg)
    (index : IndexMode) :
    (Instr.loadStoreImm op rt rn index).checksSPAlignment = true ↔ rn = 31#5 := by
  simp [Instr.checksSPAlignment]

/-- The instructions that call `CheckSPAlignment()` are exactly the loads and stores whose
base register is 31: `Instr.checksSPAlignment` is true for these and false for every other
instruction of the slice, whatever the register `rt` and the form are. So the guard of
`MState.step` for a misaligned stack pointer applies to these and to no other; ADD
(immediate), which uses the stack pointer as well, is not among them. -/
theorem Instr.checksSPAlignment_eq_true_iff (instr : Instr) :
    instr.checksSPAlignment = true ↔ ∃ op rt index, instr = .loadStoreImm op rt 31#5 index := by
  cases instr <;> simp [Instr.checksSPAlignment]

/-- The two forms of the immediate of ADD (immediate) are equal: the Decode line
`if sh == '0' then Zeros{12}::imm12 else imm12::Zeros{12}` with the Operation line
`ZeroExtend{}(imm)` (`add_addsub_imm.xml:113`, `:189`), computed with bits, and the page's
text for the operands (`add_addsub_imm.xml:138`, `:143-161`), the number `imm12`, times
4096 with `LSL #12`, as a vector of the data size. This holds at both data sizes. The
runner uses the first and the rules use the second. -/
theorem addSubImmValue_eq_spec (w : Width) (imm12 : BitVec 12) (shift12 : Bool) :
    addSubImmValue w imm12 shift12 = Spec.addSubImmValue w imm12 shift12 :=
  Silmaril.Proofs.Machine.AArch64.Step.addSubImmValue_eq_spec w imm12 shift12

/-- As a number, the whole-number immediate of ADD (immediate) is `imm12`, times 4096 when
`shift12` is set. Nothing wraps: the number is at most `4095 * 4096`, which is below
`2 ^ 32`. -/
theorem Spec.addSubImmValue_toNat (w : Width) (imm12 : BitVec 12) (shift12 : Bool) :
    (Spec.addSubImmValue w imm12 shift12).toNat =
      if shift12 then imm12.toNat * 4096 else imm12.toNat :=
  Silmaril.Proofs.Machine.AArch64.Step.spec_addSubImmValue_toNat w imm12 shift12

/-! ## What each instruction does

Each equation is the instruction page's Operation section with the PC advanced, written
with the register accessors. The Arm lines are quoted at `Instr.exec`. The equations
without a hypothesis hold by `rfl`, but `exec_ldrb_offset`, which states the offset of LDRB
without the shift by 0; those for LDRB, LDR and STR with a hypothesis about the load or the
store (`…_of_load`, `…_of_store`, `…_of_fault`) are one branch of the `match` in the
equation before them. -/

namespace Instr

variable (m : MState)

/-- Executing an instruction never gives `fetchFault`: that outcome is for the fetch. -/
theorem exec_ne_fetchFault (instr : Instr) : instr.exec m ≠ .fetchFault :=
  Silmaril.Proofs.Machine.AArch64.Step.exec_ne_fetchFault instr m

/-- ADD (shifted register), `add_addsub_shift.xml:213-219`: `Rd = Rn + ShiftReg(Rm)`, no
flag write, `PC + 4`. -/
theorem exec_add (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
    (Instr.addSubShifted w .add false rd rn rm shift amount).exec m =
      .retired ⟨(m.core.writeX w rd (addWithCarry (m.core.readX w rn)
        (shiftReg m.core w rm shift amount.toNat) false).1).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- ADDS (shifted register), `adds_addsub_shift.xml:227-236`: as ADD, and the flags are
those of the same `AddWithCarry`. -/
theorem exec_adds (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
    (Instr.addSubShifted w .add true rd rn rm shift amount).exec m =
      .retired ⟨((m.core.writeX w rd (addWithCarry (m.core.readX w rn)
          (shiftReg m.core w rm shift amount.toNat) false).1).setNZCV
        (addWithCarry (m.core.readX w rn)
          (shiftReg m.core w rm shift amount.toNat) false).2).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- SUB (shifted register), `sub_addsub_shift.xml:226-232`:
`Rd = Rn + NOT ShiftReg(Rm) + 1`, no flag write, `PC + 4`. -/
theorem exec_sub (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
    (Instr.addSubShifted w .sub false rd rn rm shift amount).exec m =
      .retired ⟨(m.core.writeX w rd (addWithCarry (m.core.readX w rn)
        (~~~shiftReg m.core w rm shift amount.toNat) true).1).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- SUBS (shifted register), `subs_addsub_shift.xml:231-240`: as SUB, and the flags are
those of the same `AddWithCarry`. -/
theorem exec_subs (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
    (Instr.addSubShifted w .sub true rd rn rm shift amount).exec m =
      .retired ⟨((m.core.writeX w rd (addWithCarry (m.core.readX w rn)
          (~~~shiftReg m.core w rm shift amount.toNat) true).1).setNZCV
        (addWithCarry (m.core.readX w rn)
          (~~~shiftReg m.core w rm shift amount.toNat) true).2).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- ADD writes the wrapped sum: `AddWithCarry` with carry-in 0 gives `Rn + ShiftReg(Rm)`
modulo `2^datasize` (`addWithCarry_false_fst`). -/
theorem exec_add_eq (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
    (Instr.addSubShifted w .add false rd rn rm shift amount).exec m =
      .retired ⟨(m.core.writeX w rd (m.core.readX w rn +
        shiftReg m.core w rm shift amount.toNat)).setPC (m.core.pc + 4), m.memory⟩ := by
  rw [exec_add, addWithCarry_false_fst]

/-- SUB writes the wrapped difference: `AddWithCarry` of `Rn`, `NOT ShiftReg(Rm)` and
carry-in 1 gives `Rn - ShiftReg(Rm)` modulo `2^datasize` (`addWithCarry_not_true_fst`). -/
theorem exec_sub_eq (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
    (Instr.addSubShifted w .sub false rd rn rm shift amount).exec m =
      .retired ⟨(m.core.writeX w rd (m.core.readX w rn -
        shiftReg m.core w rm shift amount.toNat)).setPC (m.core.pc + 4), m.memory⟩ := by
  rw [exec_sub, addWithCarry_not_true_fst]

/-- ORR (shifted register), `orr_log_shift.xml:229-233`: `Rd = Rn OR ShiftReg(Rm)`, no
flag write, `PC + 4`. -/
theorem exec_orr (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
    (Instr.logicalShifted w .orr rd rn rm shift amount).exec m = .retired
      ⟨(m.core.writeX w rd (m.core.readX w rn ||| shiftReg m.core w rm shift amount.toNat)).setPC
        (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- MOV (register), the alias of ORR with register 31 as the first operand, `LSL` and an
amount of 0 (`orr_log_shift.xml:31`): `Rd = Rm`. The first operand is the zero register,
`0 OR x` is `x`, and a shift by 0 leaves the register value as it is. -/
theorem exec_mov (w : Width) (rd rm : Reg) :
    (Instr.logicalShifted w .orr rd 31#5 rm .lsl 0#6).exec m = .retired
      ⟨(m.core.writeX w rd (m.core.readX w rm)).setPC (m.core.pc + 4), m.memory⟩ := by
  simp [exec_orr, shiftReg, State.readX]

/-- CSEL, `csel.xml:241-248`: `Rd = Rn` if the condition holds on the incoming flags,
otherwise `Rd = Rm`; `PC + 4`. -/
theorem exec_csel (w : Width) (rd rn rm : Reg) (cond : BitVec 4) :
    (Instr.condSelect w .csel rd rn rm cond).exec m =
      .retired ⟨(m.core.writeX w rd (if condHolds cond m.core.nzcv then m.core.readX w rn
        else m.core.readX w rm)).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- CSINV, `csinv.xml:258-265`: `Rd = Rn` if the condition holds on the incoming flags,
otherwise `Rd = NOT Rm`; `PC + 4`. -/
theorem exec_csinv (w : Width) (rd rn rm : Reg) (cond : BitVec 4) :
    (Instr.condSelect w .csinv rd rn rm cond).exec m =
      .retired ⟨(m.core.writeX w rd (if condHolds cond m.core.nzcv then m.core.readX w rn
        else ~~~(m.core.readX w rm))).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- B.cond, `b_cond.xml:167-172`: if the condition holds on the incoming flags, the PC
becomes `PC + SignExtend(imm19::'00')`, added on 64 bits; otherwise `PC + 4`. Nothing else
changes: no register, no flag, no memory. -/
theorem exec_bCond (cond : BitVec 4) (imm19 : BitVec 19) :
    (Instr.bCond cond imm19).exec m = .retired ⟨m.core.setPC
      (if condHolds cond m.core.nzcv then m.core.pc + branchOffset imm19 else m.core.pc + 4),
      m.memory⟩ :=
  rfl

/-- RET, `ret.xml:106-116`: the PC becomes the 64-bit value of register `rn`, read with
`X{}`; nothing else changes. The target is not checked for alignment. -/
theorem exec_ret (rn : Reg) :
    (Instr.ret rn).exec m = .retired ⟨m.core.setPC (m.core.readX .w64 rn), m.memory⟩ :=
  rfl

/-- CBZ, `cbz.xml:119-125`: if register `rt`, read with `X{}` at the data size, is zero,
the PC becomes `PC + SignExtend(imm19::'00')`, added on 64 bits; otherwise `PC + 4`.
Nothing else changes: no register, no flag, no memory. -/
theorem exec_cbz (w : Width) (rt : Reg) (imm19 : BitVec 19) :
    (Instr.compareBranch w .cbz rt imm19).exec m = .retired ⟨m.core.setPC
      (if m.core.readX w rt == 0#w.bits then m.core.pc + branchOffset imm19 else m.core.pc + 4),
      m.memory⟩ :=
  rfl

/-- CBNZ, `cbnz.xml:119-125`: as CBZ with the test inverted. If register `rt` is not zero,
the PC becomes `PC + SignExtend(imm19::'00')`; otherwise `PC + 4`. -/
theorem exec_cbnz (w : Width) (rt : Reg) (imm19 : BitVec 19) :
    (Instr.compareBranch w .cbnz rt imm19).exec m = .retired ⟨m.core.setPC
      (if !(m.core.readX w rt == 0#w.bits) then m.core.pc + branchOffset imm19
        else m.core.pc + 4), m.memory⟩ :=
  rfl

/-- MOVZ, `movz.xml:151-155`: `Rd` gets `imm16` at bit position `16 * hw` and zeros
elsewhere, no flag write, `PC + 4`. -/
theorem exec_movz (w : Width) (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) :
    (Instr.moveWide w .movz rd imm16 hw).exec m = .retired
      ⟨(m.core.writeX w rd (moveWideValue w imm16 hw)).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- NOP, `nop.xml:95`: `PC + 4`, and nothing else changes. -/
theorem exec_nop : Instr.nop.exec m = .retired ⟨m.core.setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- LDRB with an unsigned offset, `ldrb_imm.xml:303-334` with `wback = FALSE` and
`postindex = FALSE`: the byte at the base (register `rn`, the stack pointer if 31) plus
`imm12` is loaded. If the load fails the outcome is `dataFault`. Otherwise `Wt` gets the
byte zero-extended, and `PC + 4`; the base register is not written. -/
theorem exec_ldrb_offset (rt rn : Reg) (imm12 : BitVec 12) :
    (Instr.loadStoreImm .ldrb rt rn (.unsignedOffset imm12)).exec m =
      match loadByte m.memory (m.core.readXSP .w64 rn + imm12.setWidth 64) with
      | none => .dataFault
      | some byte => .retired
          ⟨(m.core.writeX .w32 rt (byte.setWidth 32)).setPC (m.core.pc + 4), m.memory⟩ := by
  rw [← BitVec.shiftLeft_zero (x := imm12.setWidth 64)]; rfl

/-- LDRB with pre-index, `ldrb_imm.xml:303-334` with `wback = TRUE` and
`postindex = FALSE`: the byte at the base plus `imm9`, sign-extended, is loaded. If the
load fails the outcome is `dataFault`. Otherwise `Wt` gets the byte zero-extended, then the
base register gets that same address, and `PC + 4`. -/
theorem exec_ldrb_pre (rt rn : Reg) (imm9 : BitVec 9) :
    (Instr.loadStoreImm .ldrb rt rn (.preIndex imm9)).exec m =
      match loadByte m.memory (m.core.readXSP .w64 rn + imm9.signExtend 64) with
      | none => .dataFault
      | some byte => .retired
          ⟨((m.core.writeX .w32 rt (byte.setWidth 32)).writeXSP .w64 rn
            (m.core.readXSP .w64 rn + imm9.signExtend 64)).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- LDRB with post-index, `ldrb_imm.xml:303-334` with `wback = TRUE` and
`postindex = TRUE`: the byte at the base is loaded, with no offset. If the load fails the
outcome is `dataFault`. Otherwise `Wt` gets the byte zero-extended, then the base register
gets the base plus `imm9`, sign-extended, and `PC + 4`. -/
theorem exec_ldrb_post (rt rn : Reg) (imm9 : BitVec 9) :
    (Instr.loadStoreImm .ldrb rt rn (.postIndex imm9)).exec m =
      match loadByte m.memory (m.core.readXSP .w64 rn) with
      | none => .dataFault
      | some byte => .retired
          ⟨((m.core.writeX .w32 rt (byte.setWidth 32)).writeXSP .w64 rn
            (m.core.readXSP .w64 rn + imm9.signExtend 64)).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- LDRB with an unsigned offset when the byte loads: `Wt` gets the byte zero-extended and
the PC advances by 4. This is the form to rewrite with: it has no `match`. -/
theorem exec_ldrb_offset_of_load {rt rn : Reg} {imm12 : BitVec 12} {byte : BitVec 8}
    (loaded : loadByte m.memory (m.core.readXSP .w64 rn + imm12.setWidth 64) = some byte) :
    (Instr.loadStoreImm .ldrb rt rn (.unsignedOffset imm12)).exec m = .retired
      ⟨(m.core.writeX .w32 rt (byte.setWidth 32)).setPC (m.core.pc + 4), m.memory⟩ := by
  rw [exec_ldrb_offset, loaded]

/-- LDRB with an unsigned offset when the load fails: `dataFault`, whatever the target
register is. -/
theorem exec_ldrb_offset_of_fault {rt rn : Reg} {imm12 : BitVec 12}
    (failed : loadByte m.memory (m.core.readXSP .w64 rn + imm12.setWidth 64) = none) :
    (Instr.loadStoreImm .ldrb rt rn (.unsignedOffset imm12)).exec m = .dataFault := by
  rw [exec_ldrb_offset, failed]

/-- LDRB with pre-index when the byte loads: `Wt` gets the byte zero-extended, the base
register gets the address that was read, and the PC advances by 4. -/
theorem exec_ldrb_pre_of_load {rt rn : Reg} {imm9 : BitVec 9} {byte : BitVec 8}
    (loaded : loadByte m.memory (m.core.readXSP .w64 rn + imm9.signExtend 64) = some byte) :
    (Instr.loadStoreImm .ldrb rt rn (.preIndex imm9)).exec m = .retired
      ⟨((m.core.writeX .w32 rt (byte.setWidth 32)).writeXSP .w64 rn
        (m.core.readXSP .w64 rn + imm9.signExtend 64)).setPC (m.core.pc + 4), m.memory⟩ := by
  rw [exec_ldrb_pre, loaded]

/-- LDRB with pre-index when the load fails: `dataFault`. The base register is not
written. -/
theorem exec_ldrb_pre_of_fault {rt rn : Reg} {imm9 : BitVec 9}
    (failed : loadByte m.memory (m.core.readXSP .w64 rn + imm9.signExtend 64) = none) :
    (Instr.loadStoreImm .ldrb rt rn (.preIndex imm9)).exec m = .dataFault := by
  rw [exec_ldrb_pre, failed]

/-- LDRB with post-index when the byte loads: `Wt` gets the byte zero-extended, the base
register gets the base plus the offset, and the PC advances by 4. -/
theorem exec_ldrb_post_of_load {rt rn : Reg} {imm9 : BitVec 9} {byte : BitVec 8}
    (loaded : loadByte m.memory (m.core.readXSP .w64 rn) = some byte) :
    (Instr.loadStoreImm .ldrb rt rn (.postIndex imm9)).exec m = .retired
      ⟨((m.core.writeX .w32 rt (byte.setWidth 32)).writeXSP .w64 rn
        (m.core.readXSP .w64 rn + imm9.signExtend 64)).setPC (m.core.pc + 4), m.memory⟩ := by
  rw [exec_ldrb_post, loaded]

/-- LDRB with post-index when the load fails: `dataFault`. The base register is not
written. -/
theorem exec_ldrb_post_of_fault {rt rn : Reg} {imm9 : BitVec 9}
    (failed : loadByte m.memory (m.core.readXSP .w64 rn) = none) :
    (Instr.loadStoreImm .ldrb rt rn (.postIndex imm9)).exec m = .dataFault := by
  rw [exec_ldrb_post, failed]

/-- BRK, `brk.xml:95`: the outcome is `trapped imm16`, with `imm16` the immediate of the
instruction (`comment` in `brk.xml:76`). No state follows: no register, no flag, no memory
and no PC. -/
theorem exec_brk (imm16 : BitVec 16) : (Instr.brk imm16).exec m = .trapped imm16 := rfl

/-- ADD (immediate), `add_addsub_imm.xml:188-198`: `Rd = Rn + imm`, with register 31 as the
stack pointer for both `rn` and `rd`, no flag write, `PC + 4`. The immediate is
`addSubImmValue`: `imm12`, shifted left by 12 when `shift12`. -/
theorem exec_addImm (w : Width) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) :
    (Instr.addSubImm w .add rd rn imm12 shift12).exec m = .retired
      ⟨(m.core.writeXSP w rd (addWithCarry (m.core.readXSP w rn)
        (addSubImmValue w imm12 shift12) false).1).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- ADD (immediate) writes the wrapped sum: `AddWithCarry` with carry-in 0 gives
`Rn + imm` modulo `2^datasize` (`addWithCarry_false_fst`). -/
theorem exec_addImm_eq (w : Width) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) :
    (Instr.addSubImm w .add rd rn imm12 shift12).exec m = .retired
      ⟨(m.core.writeXSP w rd (m.core.readXSP w rn + addSubImmValue w imm12 shift12)).setPC
        (m.core.pc + 4), m.memory⟩ := by
  rw [exec_addImm, addWithCarry_false_fst]

/-- LDR with an unsigned offset, `ldr_imm_gen.xml:378-409` with `wback = FALSE` and
`postindex = FALSE`: the four or eight bytes at the base (register `rn`, the stack pointer
if 31) plus `imm12` shifted left by the scale are loaded. If the load fails the outcome is
`dataFault`. Otherwise `rt` gets the value, written with `X{}` at the data size, and
`PC + 4`; the base register is not written. One statement for both data sizes. -/
theorem exec_ldr_offset (w : Width) (rt rn : Reg) (imm12 : BitVec 12) :
    (Instr.loadStoreImm (.ldr w) rt rn (.unsignedOffset imm12)).exec m =
      match loadWidth m.memory
        (m.core.readXSP .w64 rn + imm12.setWidth 64 <<< (LoadStoreOp.ldr w).scale) w with
      | none => .dataFault
      | some value => .retired
          ⟨(m.core.writeX w rt value).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- LDR with pre-index, `ldr_imm_gen.xml:378-409` with `wback = TRUE` and
`postindex = FALSE`: the bytes at the base plus `imm9`, sign-extended, are loaded. If the
load fails the outcome is `dataFault`. Otherwise `rt` gets the value, then the base
register gets that same address, and `PC + 4`. -/
theorem exec_ldr_pre (w : Width) (rt rn : Reg) (imm9 : BitVec 9) :
    (Instr.loadStoreImm (.ldr w) rt rn (.preIndex imm9)).exec m =
      match loadWidth m.memory (m.core.readXSP .w64 rn + imm9.signExtend 64) w with
      | none => .dataFault
      | some value => .retired
          ⟨((m.core.writeX w rt value).writeXSP .w64 rn
            (m.core.readXSP .w64 rn + imm9.signExtend 64)).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- LDR with post-index, `ldr_imm_gen.xml:378-409` with `wback = TRUE` and
`postindex = TRUE`: the bytes at the base are loaded, with no offset. If the load fails the
outcome is `dataFault`. Otherwise `rt` gets the value, then the base register gets the base
plus `imm9`, sign-extended, and `PC + 4`. -/
theorem exec_ldr_post (w : Width) (rt rn : Reg) (imm9 : BitVec 9) :
    (Instr.loadStoreImm (.ldr w) rt rn (.postIndex imm9)).exec m =
      match loadWidth m.memory (m.core.readXSP .w64 rn) w with
      | none => .dataFault
      | some value => .retired
          ⟨((m.core.writeX w rt value).writeXSP .w64 rn
            (m.core.readXSP .w64 rn + imm9.signExtend 64)).setPC (m.core.pc + 4), m.memory⟩ :=
  rfl

/-- LDR with an unsigned offset when the bytes load: `rt` gets the value and the PC
advances by 4. This is the form to rewrite with: it has no `match`. -/
theorem exec_ldr_offset_of_load {w : Width} {rt rn : Reg} {imm12 : BitVec 12}
    {value : BitVec w.bits}
    (loaded : loadWidth m.memory
      (m.core.readXSP .w64 rn + imm12.setWidth 64 <<< (LoadStoreOp.ldr w).scale) w =
        some value) :
    (Instr.loadStoreImm (.ldr w) rt rn (.unsignedOffset imm12)).exec m = .retired
      ⟨(m.core.writeX w rt value).setPC (m.core.pc + 4), m.memory⟩ := by
  rw [exec_ldr_offset, loaded]

/-- LDR with an unsigned offset when the load fails: `dataFault`, whatever the target
register is. -/
theorem exec_ldr_offset_of_fault {w : Width} {rt rn : Reg} {imm12 : BitVec 12}
    (failed : loadWidth m.memory
      (m.core.readXSP .w64 rn + imm12.setWidth 64 <<< (LoadStoreOp.ldr w).scale) w = none) :
    (Instr.loadStoreImm (.ldr w) rt rn (.unsignedOffset imm12)).exec m = .dataFault := by
  rw [exec_ldr_offset, failed]

/-- LDR with pre-index when the bytes load: `rt` gets the value, the base register gets
the address that was read, and the PC advances by 4. -/
theorem exec_ldr_pre_of_load {w : Width} {rt rn : Reg} {imm9 : BitVec 9} {value : BitVec w.bits}
    (loaded : loadWidth m.memory (m.core.readXSP .w64 rn + imm9.signExtend 64) w = some value) :
    (Instr.loadStoreImm (.ldr w) rt rn (.preIndex imm9)).exec m = .retired
      ⟨((m.core.writeX w rt value).writeXSP .w64 rn
        (m.core.readXSP .w64 rn + imm9.signExtend 64)).setPC (m.core.pc + 4), m.memory⟩ := by
  rw [exec_ldr_pre, loaded]

/-- LDR with pre-index when the load fails: `dataFault`, which carries no state. -/
theorem exec_ldr_pre_of_fault {w : Width} {rt rn : Reg} {imm9 : BitVec 9}
    (failed : loadWidth m.memory (m.core.readXSP .w64 rn + imm9.signExtend 64) w = none) :
    (Instr.loadStoreImm (.ldr w) rt rn (.preIndex imm9)).exec m = .dataFault := by
  rw [exec_ldr_pre, failed]

/-- LDR with post-index when the bytes load: `rt` gets the value, the base register gets
the base plus the offset, and the PC advances by 4. -/
theorem exec_ldr_post_of_load {w : Width} {rt rn : Reg} {imm9 : BitVec 9} {value : BitVec w.bits}
    (loaded : loadWidth m.memory (m.core.readXSP .w64 rn) w = some value) :
    (Instr.loadStoreImm (.ldr w) rt rn (.postIndex imm9)).exec m = .retired
      ⟨((m.core.writeX w rt value).writeXSP .w64 rn
        (m.core.readXSP .w64 rn + imm9.signExtend 64)).setPC (m.core.pc + 4), m.memory⟩ := by
  rw [exec_ldr_post, loaded]

/-- LDR with post-index when the load fails: `dataFault`, which carries no state. -/
theorem exec_ldr_post_of_fault {w : Width} {rt rn : Reg} {imm9 : BitVec 9}
    (failed : loadWidth m.memory (m.core.readXSP .w64 rn) w = none) :
    (Instr.loadStoreImm (.ldr w) rt rn (.postIndex imm9)).exec m = .dataFault := by
  rw [exec_ldr_post, failed]

/-- STR with an unsigned offset, `str_imm_gen.xml:371-406` with `wback = FALSE` and
`postindex = FALSE`: the four or eight bytes of `rt`, read with `X{}` at the data size (31
is the zero register), are stored at the base (register `rn`, the stack pointer if 31) plus
`imm12` shifted left by the scale. If the store fails the outcome is `dataFault`. Otherwise
the memory is the one with the bytes written, and `PC + 4`; no register is written. One
statement for both data sizes. -/
theorem exec_str_offset (w : Width) (rt rn : Reg) (imm12 : BitVec 12) :
    (Instr.loadStoreImm (.str w) rt rn (.unsignedOffset imm12)).exec m =
      match storeWidth m.memory
        (m.core.readXSP .w64 rn + imm12.setWidth 64 <<< (LoadStoreOp.str w).scale) w
        (m.core.readX w rt) with
      | none => .dataFault
      | some memory' => .retired ⟨m.core.setPC (m.core.pc + 4), memory'⟩ :=
  rfl

/-- STR with pre-index, `str_imm_gen.xml:371-406` with `wback = TRUE` and
`postindex = FALSE`: the bytes of `rt` are stored at the base plus `imm9`, sign-extended.
If the store fails the outcome is `dataFault`. Otherwise the memory is the one with the
bytes written, the base register gets that same address, and `PC + 4`. -/
theorem exec_str_pre (w : Width) (rt rn : Reg) (imm9 : BitVec 9) :
    (Instr.loadStoreImm (.str w) rt rn (.preIndex imm9)).exec m =
      match storeWidth m.memory (m.core.readXSP .w64 rn + imm9.signExtend 64) w
        (m.core.readX w rt) with
      | none => .dataFault
      | some memory' => .retired
          ⟨(m.core.writeXSP .w64 rn (m.core.readXSP .w64 rn + imm9.signExtend 64)).setPC
            (m.core.pc + 4), memory'⟩ :=
  rfl

/-- STR with post-index, `str_imm_gen.xml:371-406` with `wback = TRUE` and
`postindex = TRUE`: the bytes of `rt` are stored at the base, with no offset. If the store
fails the outcome is `dataFault`. Otherwise the memory is the one with the bytes written,
the base register gets the base plus `imm9`, sign-extended, and `PC + 4`. -/
theorem exec_str_post (w : Width) (rt rn : Reg) (imm9 : BitVec 9) :
    (Instr.loadStoreImm (.str w) rt rn (.postIndex imm9)).exec m =
      match storeWidth m.memory (m.core.readXSP .w64 rn) w (m.core.readX w rt) with
      | none => .dataFault
      | some memory' => .retired
          ⟨(m.core.writeXSP .w64 rn (m.core.readXSP .w64 rn + imm9.signExtend 64)).setPC
            (m.core.pc + 4), memory'⟩ :=
  rfl

/-- STR with an unsigned offset when the bytes are stored: the memory is `memory'`, the
registers are as before, and the PC advances by 4. This is the form to use for a concrete
store: it has no `match`. -/
theorem exec_str_offset_of_store {w : Width} {rt rn : Reg} {imm12 : BitVec 12}
    {memory' : Memory}
    (stored : storeWidth m.memory
      (m.core.readXSP .w64 rn + imm12.setWidth 64 <<< (LoadStoreOp.str w).scale) w
      (m.core.readX w rt) = some memory') :
    (Instr.loadStoreImm (.str w) rt rn (.unsignedOffset imm12)).exec m = .retired
      ⟨m.core.setPC (m.core.pc + 4), memory'⟩ := by
  rw [exec_str_offset, stored]

/-- STR with an unsigned offset when the store fails: `dataFault`, which carries no
state. -/
theorem exec_str_offset_of_fault {w : Width} {rt rn : Reg} {imm12 : BitVec 12}
    (failed : storeWidth m.memory
      (m.core.readXSP .w64 rn + imm12.setWidth 64 <<< (LoadStoreOp.str w).scale) w
      (m.core.readX w rt) = none) :
    (Instr.loadStoreImm (.str w) rt rn (.unsignedOffset imm12)).exec m = .dataFault := by
  rw [exec_str_offset, failed]

/-- STR with pre-index when the bytes are stored: the memory is `memory'`, the base
register gets the address that was written to, and the PC advances by 4. -/
theorem exec_str_pre_of_store {w : Width} {rt rn : Reg} {imm9 : BitVec 9} {memory' : Memory}
    (stored : storeWidth m.memory (m.core.readXSP .w64 rn + imm9.signExtend 64) w
      (m.core.readX w rt) = some memory') :
    (Instr.loadStoreImm (.str w) rt rn (.preIndex imm9)).exec m = .retired
      ⟨(m.core.writeXSP .w64 rn (m.core.readXSP .w64 rn + imm9.signExtend 64)).setPC
        (m.core.pc + 4), memory'⟩ := by
  rw [exec_str_pre, stored]

/-- STR with pre-index when the store fails: `dataFault`, which carries no state. -/
theorem exec_str_pre_of_fault {w : Width} {rt rn : Reg} {imm9 : BitVec 9}
    (failed : storeWidth m.memory (m.core.readXSP .w64 rn + imm9.signExtend 64) w
      (m.core.readX w rt) = none) :
    (Instr.loadStoreImm (.str w) rt rn (.preIndex imm9)).exec m = .dataFault := by
  rw [exec_str_pre, failed]

/-- STR with post-index when the bytes are stored: the memory is `memory'`, the base
register gets the base plus the offset, and the PC advances by 4. -/
theorem exec_str_post_of_store {w : Width} {rt rn : Reg} {imm9 : BitVec 9} {memory' : Memory}
    (stored : storeWidth m.memory (m.core.readXSP .w64 rn) w (m.core.readX w rt) =
      some memory') :
    (Instr.loadStoreImm (.str w) rt rn (.postIndex imm9)).exec m = .retired
      ⟨(m.core.writeXSP .w64 rn (m.core.readXSP .w64 rn + imm9.signExtend 64)).setPC
        (m.core.pc + 4), memory'⟩ := by
  rw [exec_str_post, stored]

/-- STR with post-index when the store fails: `dataFault`, which carries no state. -/
theorem exec_str_post_of_fault {w : Width} {rt rn : Reg} {imm9 : BitVec 9}
    (failed : storeWidth m.memory (m.core.readXSP .w64 rn) w (m.core.readX w rt) = none) :
    (Instr.loadStoreImm (.str w) rt rn (.postIndex imm9)).exec m = .dataFault := by
  rw [exec_str_post, failed]

end Instr

/-! ## Shift -/

/-- `ShiftType_LSL`: `LSL(X{}(m), amount)`, zeros shifted in from the right. -/
theorem shiftReg_lsl (s : State) (w : Width) (m : Reg) (amount : Nat) :
    shiftReg s w m .lsl amount = s.readX w m <<< amount := rfl

/-- `ShiftType_LSR`: `LSR(X{}(m), amount)`, zeros shifted in from the left. -/
theorem shiftReg_lsr (s : State) (w : Width) (m : Reg) (amount : Nat) :
    shiftReg s w m .lsr amount = s.readX w m >>> amount := rfl

/-- `ShiftType_ASR`: `ASR(X{}(m), amount)`, copies of the sign bit shifted in from the
left. -/
theorem shiftReg_asr (s : State) (w : Width) (m : Reg) (amount : Nat) :
    shiftReg s w m .asr amount = (s.readX w m).sshiftRight amount := rfl

/-- `ShiftType_ROR`: `ROR(X{}(m), amount)`, the bits shifted out on the right come back in
on the left. -/
theorem shiftReg_ror (s : State) (w : Width) (m : Reg) (amount : Nat) :
    shiftReg s w m .ror amount = (s.readX w m).rotateRight amount := rfl

/-- `LSL #0` leaves the register value as it is. This is the form the assembler writes
without a shift, for example `ADDS W0, W0, W1`. -/
theorem shiftReg_lsl_zero (s : State) (w : Width) (m : Reg) :
    shiftReg s w m .lsl 0 = s.readX w m := by
  simp [shiftReg]

end Silmaril.Machine.AArch64
