module

public import Silmaril.Machine.AArch64.Step.Examples.Defs
public import Silmaril.Machine.AArch64.Step.Thms
public import Silmaril.Machine.AArch64.Decode.Thms

/-!
# AArch64 step: worked examples

Steps of the example machine of `Silmaril.Machine.AArch64.Step.Examples.Defs`, with the
expected states worked out by hand. They are evidence for `fetch`, `Instr.exec` and
`MState.step`. The examples from "The second memory" on use `loadMemory` and `loadCore` of
that module, and the sections after them also `stackMemory` and three of the memories of
one word; the examples of BRK, ADD (immediate), LDR and STR use `storeMemory` and `loadCore`,
and two of BRK the memories `lastBrkMemory` and `nearLastBrkMemory`; the others use
`memory`.

* **A run of three instructions.** `fetch_1000`, `fetch_1004`, `fetch_1008`: the three
  words. `step_adds`, `step_csinv`, `step_ret`: the three steps of the saturating addition
  `0xFFFFFFFF + 1`, which ends with W0 = `0xFFFFFFFF` and the PC at the return address.
  `core1_x0`, `core2_x0`: X0 after the first and the second step, as 64-bit values.
* **A second run.** `fetch_5000` to `fetch_500C`, then `step_cmp`, `step_csel`, `step_sub`,
  `step_add_shifted`: a compare into the zero register, a select whose condition holds, a
  64-bit subtraction, and an addition with a shifted operand. `second4_x0`: X0 at the end.
* **Fetch faults.** `step_misaligned`, `step_not_executable`, `step_unmapped`.
* **Execute needs no read permission.** `fetch_3000`, `step_execute_only`,
  `load_execute_only`.
* **No claim.** `fetch_100C`, `step_undecodable`, `fetch_last`, `step_last_address`.
* **RET.** `step_ret_misaligned`, `step_after_ret_misaligned`: a RET to a misaligned
  address retires, and the step after it is the fetch fault. `exec_ret_zr`: RET with
  register 31 reads the zero register, so the PC becomes 0.
* **B.cond.** `branchOffset_forward`, `branchOffset_backward`, `branchOffset_largest`,
  `branchOffset_smallest`: the offset for four values of `imm19`. `exec_blt_taken`,
  `exec_blt_not_taken`, `exec_beq_backward`: a branch that is taken, one that is not, and
  one to a lower address.
* **ORR.** `exec_orr_x`, `exec_orr_ror`, `exec_mov_w`: a 64-bit OR of two registers, one
  with a rotated operand, and the alias MOV at 32 bits.
* **The second memory.** `loadMemory_wellFormed`; `fetch_load_1000` to `fetch_load_1030`,
  its thirteen words.
* **LDRB.** `step_ldrb_offset`, `step_ldrb_pre`, `step_ldrb_post`: the three forms, with
  the same base and, for the last two, the same offset. `step_ldrb_sp`,
  `step_ldrb_sp_post`: the stack pointer as the base, read and written back.
  `step_ldrb_sp_misaligned`, `step_ldrb_sp_after_post`, `step_ldrb_sp_misaligned_unmapped`:
  a misaligned stack pointer as the base gives `unsupported`, also where the load would
  fail. `step_ldrb_offset_sp_misaligned`, `step_ldrb_zr`: a misaligned stack pointer does
  not matter for a load from another base. `step_ldrb_sp_unmapped`,
  `step_ldrb_not_readable`, `step_ldrb_zr_not_readable`, `step_ldrb_zr_unmapped`,
  `step_ldrb_pre_unmapped`: loads that fail give `dataFault`, into register 31 too.
  `step_ldrb_post_last_byte`: with the base that makes the pre-index load fail, the
  post-index load succeeds. `step_ldrb_overlap_unsupported`: the word with writeback whose
  base is its target is not decoded.
* **CBZ and CBNZ.** `step_cbz_taken`, `step_cbz_taken_upper`, `step_cbz_not_taken`,
  `step_cbnz_taken`, `step_cbnz_not_taken`, `step_cbnz_not_taken_upper`: both
  instructions, taken and not taken, and a register that is zero in its low half only.
* **MOVZ and NOP.** `step_movz`, `step_nop`, `step_hint_unsupported`.
* **More loads on the second memory.** `step_ldrb_read_only`, `step_ldrb_from_code`: a
  load from a region that may not be written, and from the code. `step_ldrb_sp_low`,
  `step_ldrb_sp_post_misaligned`: the stack pointer at another multiple of 16, and the
  post-index form with a misaligned one.
* **The third memory.** `stackMemory_wellFormed`; `fetch_stack_1000`, `fetch_stack_1004`,
  `fetch_stack_1008`, `fetch_stack_3000`. `step_ldrb_sp_pre`, `step_ldrb_sp_pre_misaligned`:
  the pre-index form with the stack pointer as the base, aligned and not.
  `step_ldrb_sp_odd_offset`, `step_ldrb_sp_odd_misaligned`: the guard is about the stack
  pointer, not about the address that is read. `step_ldrb_execute_only`: a load from bytes
  that may be executed and not read is a `dataFault`.
* **Far targets and wrapping.** `exec_cbz_far`, `exec_cbz_largest_backward`,
  `exec_cbnz_largest_forward`, `exec_cbz_wraps`: branch offsets that are not small, the
  two extreme ones, and a target that wraps below zero. `exec_movz_x_shifted`: the 64-bit
  MOVZ with `hw = 1`. `exec_ldrb_pre_wraps`: the address of a load wraps below zero.
* **The last instruction address.** `fetch_lastLdrb`, `fetch_lastLdrbSp`, `fetch_lastCbz`;
  `step_ldrb_last_address`, `step_ldrb_sp_last_address`,
  `step_ldrb_sp_last_address_misaligned`, `step_cbz_last_address`: a load that would
  fault, a load from a misaligned stack pointer and a CBZ that would be taken are all
  `unsupported` there. `exec_ldrb_last_address_faults`, `exec_cbz_last_address_taken`: what
  `Instr.exec` gives for the first and the last, which is not the outcome of the step.
* **The fourth memory.** `storeMemory_wellFormed`; `fetch_store_1000` to
  `fetch_store_103c`, its sixteen words. `fetch_store_3000`, `step_ret_execute_only`: the
  RET in the bytes that may be executed and not read is fetched and retires.
* **BRK.** `step_brk`: the outcome is `trapped` with the immediate. `step_brk_misaligned`:
  at a misaligned PC inside the BRK word the outcome is `fetchFault`. `fetch_lastBrk`,
  `step_brk_last_address`: at the last instruction address a BRK is `unsupported`.
  `fetch_nearLastBrk`, `step_brk_near_last`: one instruction before it, the BRK traps.
* **ADD (immediate).** `step_add_x0_sp`, `step_add_sp_sp`: the stack pointer as the source,
  and as the source and the destination. `step_add_sp_sp_misaligned`: a stack pointer that
  is not a multiple of 16 is not checked. `step_add_w`: the 32-bit form reads bits 31:0,
  wraps at 32 bits and clears bits 63:32, where a 64-bit ADD would give another value, and
  the flags stay. `exec_add_shifted`, `exec_add_wsp`: the immediate shifted by 12, and the
  32-bit form writing a stack pointer above 4 GiB; these two words are not in the code of
  `storeMemory`, so they are statements about `Instr.exec`.
* **LDR (immediate).** `step_ldr_x`, `step_ldr_w`: eight and four of the same bytes.
  `step_ldr_w_unaligned`: an address that is not a multiple of 4 is read as any other.
  `step_ldr_x_scaled`, `step_ldr_w_scaled`: an offset of 8 bytes is `imm12 = 1` at 64 bits
  and `imm12 = 2` at 32 bits. `step_ldr_zr_not_readable`: a load into register 31 from
  bytes that may not be read is a `dataFault`. `step_ldr_x_wraps`, `step_ldr_w_last`: eight
  bytes that would pass `2^64` are a `dataFault`, and four bytes that end there load.
  `step_ldr_post_sp`, `step_ldr_post_sp_misaligned`: the stack pointer as the base, read
  and written back, and `unsupported` when it is misaligned. `step_ldr_post`: post-index
  from another base. `step_ldr_zr`, `step_ldr_zr_sp_misaligned`: a load into register 31
  that succeeds changes the PC only, also when the stack pointer is misaligned.
  `step_ldr_read_only`: a load from bytes that may not be written. `step_ldr_x_unaligned`:
  a 64-bit load from an address that is not a multiple of 8. `exec_ldr_offset_high`,
  `exec_ldr_pre_base_unmapped`, `exec_ldr_w_pre_negative`: `imm12` with its top bit set is
  not signed; pre-index reads at the base plus the offset, not at the base; a 32-bit load
  with a negative pre-index. These three words are not in the code of `storeMemory`, so
  they are statements about `Instr.exec`.
* **STR (immediate).** `step_str_x`, `step_str_w`: eight and four bytes of the same
  register, with the memory after the step; `load_after_str_x`, `load_after_str_w`: what a
  load from that memory gives. `step_str_read_only`, `step_str_execute_only`,
  `step_str_past_end`, `step_str_x_wraps`: stores that fail give `dataFault`.
  `step_str_write_only`: a store needs no read permission. `step_str_w_unaligned`: an
  unaligned store is performed. `step_str_zr`: register 31 stores zeros. `step_str_pre_sp`,
  `step_str_pre_sp_misaligned`: pre-index through the stack pointer, aligned and not.
  `step_str_pre_sp_misaligned_unmapped`: with a misaligned stack pointer the outcome is
  `unsupported` also where the store would fail. `exec_str_w_post`: a 32-bit store with
  post-index, as a statement about `Instr.exec`. `fetch_pushed_1028`,
  `step_ldr_post_sp_after_store`: a load from the memory after that store reads the stored
  value back. `step_str_sp_scaled`: a scaled offset from the stack pointer.

The memory `memory` holds no B.cond and no ORR, so the examples for these two are about
`Instr.exec` on the example states, not about a whole step. Whole steps over these words
are in `Silmaril.Machine.AArch64.Rel.Examples.Thms`, on a memory that holds them.

Every fact is checked by the kernel. A fact about the memory is proved by the recipe of
`Silmaril.Machine.AArch64.Memory.Image.Thms`, `simp only [aarch64_image]` then `decide`. A
step that faults or is `unsupported` is proved by the general statement for its cause,
applied to such a fact. A step that retires is rewritten with
`MState.step_of_fetch_decode` and then holds by `rfl`; so does the step at a BRK, whose
outcome is `trapped`. A step that loads needs one more rewrite, because `rfl` does not
evaluate a read of the memory: the equation for LDRB under a hypothesis about the load
(`Instr.exec_ldrb_offset_of_load` and the others of `Silmaril.Machine.AArch64.Step.Thms`),
where the hypothesis is a fact about the memory, proved by the recipe. For LDR the equation
is `Instr.exec_ldr_offset_of_load` or `Instr.exec_ldr_post_of_load`, and the recipe unfolds
`loadWidth` first. A step that stores is rewritten with `MState.step_of_fetch_decode` and
then closed by the equation for STR under a hypothesis about the store
(`Instr.exec_str_offset_of_store`, `Instr.exec_str_pre_of_store`), where the hypothesis is
`Image.store_memory_eq_some`: the store on an image-backed memory gives the image with the
stored bytes in front, under a decidable condition on the regions. A store that fails is
closed by `Instr.exec_str_offset_of_fault`, with the failure proved by the recipe after
`storeWidth` is unfolded. An `Outcome` holds a register file, which is a function, so
equality of outcomes is not decided by `decide`.

A fault is only evidence for the cause it names if no other cause is present. So the
misaligned PC points into mapped, executable code; the PC without execute permission is
aligned, in a readable region, and at a RET; the PC outside every region is aligned and at
stored bytes that are a RET; and each is proved from the statement for its cause.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64.Step.Examples

/-! ## A run of three instructions: `sat_add_u32` -/

/-- The bytes `00 00 01 2b` at `0x1000` are the word `0x2b010000`, `ADDS W0, W0, W1`. -/
theorem fetch_1000 : fetch memory 0x1000#64 = some 0x2b010000#32 := by
  simp only [aarch64_image]
  decide

/-- The bytes `00 30 9f 5a` at `0x1004` are `0x5a9f3000`, `CSINV W0, W0, WZR, CC`. -/
theorem fetch_1004 : fetch memory 0x1004#64 = some 0x5a9f3000#32 := by
  simp only [aarch64_image]
  decide

/-- The bytes `c0 03 5f d6` at `0x1008` are `0xd65f03c0`, `RET`. -/
theorem fetch_1008 : fetch memory 0x1008#64 = some 0xd65f03c0#32 := by
  simp only [aarch64_image]
  decide

/-- `ADDS W0, W0, W1` with W0 = `0xFFFFFFFF` and W1 = 1: W0 becomes 0, the flags become
N=0 Z=1 C=1 V=0, and the PC moves from `0x1000` to `0x1004`. -/
theorem step_adds : (⟨core0, memory⟩ : MState).step = .retired ⟨core1, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_1000 decode_2b010000 (by decide) nofun]
  rfl

/-- `CSINV W0, W0, WZR, CC` with C = 1: the condition CC (C = 0) does not hold, so W0
becomes NOT WZR = `0xFFFFFFFF`. The flags stay, and the PC moves to `0x1008`. -/
theorem step_csinv : (⟨core1, memory⟩ : MState).step = .retired ⟨core2, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_1004 decode_5a9f3000 (by decide) nofun]
  rfl

/-- `RET`: the PC becomes X30 = `0x4000`. Nothing else changes. -/
theorem step_ret :
    (⟨core2, memory⟩ : MState).step = .retired ⟨core2.setPC 0x4000#64, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_1008 decode_d65f03c0 (by decide) nofun]
  rfl

/-- After the 32-bit ADDS, all of X0 is zero: the write of W0 cleared bits 63:32, which
held `0xDEADBEEF` before. -/
theorem core1_x0 : core1.readX .w64 0 = 0x0#64 := by decide

/-- After the 32-bit CSINV, X0 is `0xFFFFFFFF` with bits 63:32 zero. -/
theorem core2_x0 : core2.readX .w64 0 = 0xFFFFFFFF#64 := by decide

/-! ## A second run: compare, select, subtract, add with a shift -/

/-- `1f 00 01 6b` at `0x5000` is `0x6b01001f`, `CMP W0, W1`. -/
theorem fetch_5000 : fetch memory 0x5000#64 = some 0x6b01001f#32 := by
  simp only [aarch64_image]
  decide

/-- `00 d0 82 1a` at `0x5004` is `0x1a82d000`, `CSEL W0, W0, W2, LE`. -/
theorem fetch_5004 : fetch memory 0x5004#64 = some 0x1a82d000#32 := by
  simp only [aarch64_image]
  decide

/-- `20 00 00 cb` at `0x5008` is `0xcb000020`, `SUB X0, X1, X0`. -/
theorem fetch_5008 : fetch memory 0x5008#64 = some 0xcb000020#32 := by
  simp only [aarch64_image]
  decide

/-- `20 0c 02 8b` at `0x500C` is `0x8b020c20`, `ADD X0, X1, X2, LSL #3`. -/
theorem fetch_500C : fetch memory 0x500C#64 = some 0x8b020c20#32 := by
  simp only [aarch64_image]
  decide

/-- `CMP W0, W1` with W0 = `0xFFFFFFFF` and W1 = 1: only the flags change, to N=1 Z=0 C=1
V=0. The carry is set because the subtraction does not borrow. The result goes to the zero
register, so X0 keeps all 64 bits. -/
theorem step_cmp : (⟨second0, memory⟩ : MState).step = .retired ⟨second1, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_5000 decode_6b01001f (by decide) nofun]
  rfl

/-- `CSEL W0, W0, W2, LE` after that compare: LE holds, so W0 is written with W0. -/
theorem step_csel : (⟨second1, memory⟩ : MState).step = .retired ⟨second2, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_5004 decode_1a82d000 (by decide) nofun]
  rfl

/-- `SUB X0, X1, X0`, a 64-bit subtraction that wraps: `1 - 0xFFFFFFFF`. The flags stay. -/
theorem step_sub : (⟨second2, memory⟩ : MState).step = .retired ⟨second3, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_5008 decode_cb000020 (by decide) nofun]
  rfl

/-- `ADD X0, X1, X2, LSL #3`: X2 = 5 is shifted left by 3 before the addition. -/
theorem step_add_shifted :
    (⟨second3, memory⟩ : MState).step = .retired ⟨second4, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_500C decode_8b020c20 (by decide) nofun]
  rfl

/-- X0 at the end of the second run is 41. -/
theorem second4_x0 : second4.readX .w64 0 = 0x29#64 := by decide

/-! ## Fetch faults -/

/-- PC = `0x1002`, inside the code but not a multiple of 4: `fetchFault`. The four bytes
from `0x1002` are mapped and executable, so the cause is the alignment alone. -/
theorem step_misaligned : (⟨core0.setPC 0x1002#64, memory⟩ : MState).step = .fetchFault :=
  MState.step_fetchFault_of_misaligned (by decide)

/-- PC = `0x2000`: aligned, in a region that is readable and writable, and the bytes there
are a RET. The region is not executable: `fetchFault`. -/
theorem step_not_executable :
    (⟨core0.setPC 0x2000#64, memory⟩ : MState).step = .fetchFault :=
  MState.step_fetchFault_of_not_executable (by decide)

/-- PC = `0x9000`: aligned, and the image holds a RET there, but no region covers the
address: `fetchFault`. -/
theorem step_unmapped : (⟨core0.setPC 0x9000#64, memory⟩ : MState).step = .fetchFault :=
  MState.step_fetchFault_of_not_executable (by decide)

/-! ## Execute needs no read permission -/

/-- The word at `0x3000`, which may be executed and not read, is fetched: a RET. -/
theorem fetch_3000 : fetch memory 0x3000#64 = some 0xd65f03c0#32 := by
  simp only [aarch64_image]
  decide

/-- PC = `0x3000`, a word that may be executed and not read: the RET there is fetched and
retires, with the PC at X30 = `0x4000`. A fetch needs execute permission, not read
permission. -/
theorem step_execute_only :
    (⟨core0.setPC 0x3000#64, memory⟩ : MState).step =
      .retired ⟨core0.setPC 0x4000#64, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_3000 decode_d65f03c0 (by decide) nofun]
  rfl

/-- The same four bytes cannot be read as data: a load at `0x3000` fails. -/
theorem load_execute_only : load memory 0x3000#64 4 = none := by
  simp only [aarch64_image]
  decide

/-! ## No claim -/

/-- The word at `0x100C` is `00000000`. -/
theorem fetch_100C : fetch memory 0x100C#64 = some 0x00000000#32 := by
  simp only [aarch64_image]
  decide

/-- The word at the last aligned address is a RET. -/
theorem fetch_last : fetch memory 0xFFFFFFFFFFFFFFFC#64 = some 0xd65f03c0#32 := by
  simp only [aarch64_image]
  decide

/-- PC = `0x100C`: the word `00000000` is fetched and is not decoded by the model. The
outcome is `unsupported` with that word. -/
theorem step_undecodable :
    (⟨core0.setPC 0x100C#64, memory⟩ : MState).step = .unsupported 0x00000000#32 :=
  MState.step_unsupported_of_decode_none fetch_100C (by decide)

/-- PC = `0xFFFFFFFFFFFFFFFC`, the last aligned address: the RET there is fetched and does
decode, and the outcome is still `unsupported` with its word. After an instruction at this
address, `PC + 4` overflows and Arm's PC "becomes UNKNOWN" (Arm ARM D7.2.1, p. D7-7640);
the model makes no claim for any instruction there. -/
theorem step_last_address :
    (⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, memory⟩ : MState).step =
      .unsupported 0xd65f03c0#32 :=
  MState.step_unsupported_of_last_address fetch_last rfl

/-! ## RET -/

/-- A RET with X30 = `0x1002`, an address that is not a multiple of 4: the RET retires and
the PC is `0x1002`. The target is not checked at the RET. -/
theorem step_ret_misaligned :
    (⟨core2.writeX .w64 30 0x1002#64, memory⟩ : MState).step =
      .retired ⟨(core2.writeX .w64 30 0x1002#64).setPC 0x1002#64, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_1008 decode_d65f03c0 (by decide) nofun]
  rfl

/-- The step after that RET gives `fetchFault`: the PC Alignment exception is "on that
instruction", the one at the misaligned PC (R_SJLDM, Arm ARM D1.4.10.1, p. D1-7258). -/
theorem step_after_ret_misaligned :
    (⟨(core2.writeX .w64 30 0x1002#64).setPC 0x1002#64, memory⟩ : MState).step =
      .fetchFault :=
  MState.step_fetchFault_of_misaligned (by decide)

/-- RET with register 31 reads the zero register, not the stack pointer: the PC becomes 0,
whatever SP holds. -/
theorem exec_ret_zr (m : MState) :
    (Instr.ret 31#5).exec m = .retired ⟨m.core.setPC 0#64, m.memory⟩ := rfl

/-! ## B.cond -/

/-- `imm19 = 4`: the offset is `4 * 4 = 16`. -/
theorem branchOffset_forward : branchOffset 4#19 = 0x10#64 := by decide

/-- `imm19 = 0x7FFFF`, all nineteen bits set, is `-1` as a signed number: the offset is
`-4`, which on 64 bits is `0xFFFFFFFF_FFFFFFFC`. The sign bit of `imm19` is copied into
bits 63:21. -/
theorem branchOffset_backward : branchOffset 0x7FFFF#19 = 0xFFFFFFFFFFFFFFFC#64 := by decide

/-- `imm19 = 0x3FFFF`, the largest positive value, `2^18 - 1`: the offset is
`2^20 - 4 = 0xFFFFC`, the largest forward branch. -/
theorem branchOffset_largest : branchOffset 0x3FFFF#19 = 0xFFFFC#64 := by decide

/-- `imm19 = 0x40000`, the sign bit alone, is `-2^18`: the offset is `-2^20`, which on 64
bits is `0xFFFFFFFF_FFF00000`, the largest backward branch. -/
theorem branchOffset_smallest : branchOffset 0x40000#19 = 0xFFFFFFFFFFF00000#64 := by decide

/-- `B.LT` with `imm19 = 4` in `second1`, where N = 1 and V = 0: LT is `N != V`, so the
branch is taken. The PC moves from `0x5004` to `0x5004 + 16 = 0x5014`. Nothing else
changes. -/
theorem exec_blt_taken :
    (Instr.bCond 0b1011#4 4#19).exec ⟨second1, memory⟩ =
      .retired ⟨second1.setPC 0x5014#64, memory⟩ := rfl

/-- The same `B.LT` in `core1`, where N = 0 and V = 0: LT does not hold, so the branch is
not taken. The PC moves from `0x1004` to `0x1008`, the next instruction. -/
theorem exec_blt_not_taken :
    (Instr.bCond 0b1011#4 4#19).exec ⟨core1, memory⟩ =
      .retired ⟨core1.setPC 0x1008#64, memory⟩ := rfl

/-- `B.EQ` with `imm19 = 0x7FFFF` in `core1`, where Z = 1: the branch is taken, with the
offset `-4`. The PC moves from `0x1004` back to `0x1000`: the offset is added to the
address of the branch itself, and the sum wraps on 64 bits. -/
theorem exec_beq_backward :
    (Instr.bCond 0b0000#4 0x7FFFF#19).exec ⟨core1, memory⟩ =
      .retired ⟨core1.setPC 0x1000#64, memory⟩ := rfl

/-! ## ORR -/

/-- `ORR X3, X1, X2` with X1 = `0xF0F0F0F0_00FF00FF` and X2 = `0x0F0F0F0F_0000FFFF`. In the
upper half every bit is set in exactly one operand: `0xFFFFFFFF`. In the lower half,
`0x00FF00FF OR 0x0000FFFF` is `0x00FFFFFF`. So X3 = `0xFFFFFFFF_00FFFFFF`. The flags stay,
and the PC moves from `0x5000` to `0x5004`. -/
theorem exec_orr_x :
    (Instr.logicalShifted .w64 .orr 3 1 2 .lsl 0).exec
        ⟨(second0.writeX .w64 1 0xF0F0F0F000FF00FF#64).writeX .w64 2 0x0F0F0F0F0000FFFF#64,
          memory⟩ =
      .retired ⟨(((second0.writeX .w64 1 0xF0F0F0F000FF00FF#64).writeX .w64 2
        0x0F0F0F0F0000FFFF#64).writeX .w64 3 0xFFFFFFFF00FFFFFF#64).setPC 0x5004#64,
        memory⟩ := rfl

/-- `ORR X3, X1, X2, ROR #3` in `second0`, where X1 = 1 and X2 = 5 = `0b101`. A rotation
to the right by 3 takes the three low bits `101` to bits 63:61 and leaves nothing below:
`0xA0000000_00000000`. With X1 = 1, X3 = `0xA0000000_00000001`. A shift to the right
would lose the three bits and give 1. -/
theorem exec_orr_ror :
    (Instr.logicalShifted .w64 .orr 3 1 2 .ror 3).exec ⟨second0, memory⟩ =
      .retired ⟨(second0.writeX .w64 3 0xA000000000000001#64).setPC 0x5004#64, memory⟩ := rfl

/-- `MOV W0, W1`, that is `ORR W0, WZR, W1`, in `second0` with SP = `0x8000` and X1 =
`0xF0F0F0F0_00FF00FF` written first; X0 holds `0xDEADBEEF_FFFFFFFF`. Register 31 as the
first operand is the zero register, so W0 = `0 OR 0x00FF00FF`, and the 32-bit write clears
bits 63:32 of X0: X0 = `0x00000000_00FF00FF`. Reading the stack pointer for register 31
would give `0x00008000 OR 0x00FF00FF = 0x00FF80FF`. A 64-bit move would copy the upper half
of X1 too and give `0xF0F0F0F0_00FF00FF`. The PC moves from `0x5000` to `0x5004`. -/
theorem exec_mov_w :
    (Instr.logicalShifted .w32 .orr 0 31 1 .lsl 0).exec
        ⟨(second0.writeSP .w64 0x8000#64).writeX .w64 1 0xF0F0F0F000FF00FF#64, memory⟩ =
      .retired ⟨(((second0.writeSP .w64 0x8000#64).writeX .w64 1 0xF0F0F0F000FF00FF#64).writeX
        .w64 0 0x0000000000FF00FF#64).setPC 0x5004#64, memory⟩ := rfl

/-! ## The second memory -/

/-- Every mapped byte of `loadMemory` has a value, and its regions do not overlap. -/
theorem loadMemory_wellFormed : loadMemory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- `01 00 40 39` at `0x1000` of `loadMemory` is `0x39400001`, `LDRB W1, [X0]`. -/
theorem fetch_load_1000 : fetch loadMemory 0x1000#64 = some 0x39400001#32 := by
  simp only [aarch64_image]
  decide

/-- `22 1c 40 38` at `0x1004` is `0x38401c22`, `LDRB W2, [X1, #1]!`. -/
theorem fetch_load_1004 : fetch loadMemory 0x1004#64 = some 0x38401c22#32 := by
  simp only [aarch64_image]
  decide

/-- `22 14 40 38` at `0x1008` is `0x38401422`, `LDRB W2, [X1], #1`. -/
theorem fetch_load_1008 : fetch loadMemory 0x1008#64 = some 0x38401422#32 := by
  simp only [aarch64_image]
  decide

/-- `e0 03 40 39` at `0x100c` is `0x394003e0`, `LDRB W0, [SP]`. -/
theorem fetch_load_100c : fetch loadMemory 0x100c#64 = some 0x394003e0#32 := by
  simp only [aarch64_image]
  decide

/-- `e0 17 40 38` at `0x1010` is `0x384017e0`, `LDRB W0, [SP], #1`. -/
theorem fetch_load_1010 : fetch loadMemory 0x1010#64 = some 0x384017e0#32 := by
  simp only [aarch64_image]
  decide

/-- `e0 03 60 39` at `0x1014` is `0x396003e0`, `LDRB W0, [SP, #2048]`. -/
theorem fetch_load_1014 : fetch loadMemory 0x1014#64 = some 0x396003e0#32 := by
  simp only [aarch64_image]
  decide

/-- `1f 00 40 39` at `0x1018` is `0x3940001f`, `LDRB WZR, [X0]`. -/
theorem fetch_load_1018 : fetch loadMemory 0x1018#64 = some 0x3940001f#32 := by
  simp only [aarch64_image]
  decide

/-- `c1 00 00 34` at `0x101c` is `0x340000c1`, `CBZ W1` to the address 24 bytes on. -/
theorem fetch_load_101c : fetch loadMemory 0x101c#64 = some 0x340000c1#32 := by
  simp only [aarch64_image]
  decide

/-- `e2 ff ff 35` at `0x1020` is `0x35ffffe2`, `CBNZ W2` to the address 4 bytes back. -/
theorem fetch_load_1020 : fetch loadMemory 0x1020#64 = some 0x35ffffe2#32 := by
  simp only [aarch64_image]
  decide

/-- `21 00 b0 52` at `0x1024` is `0x52b00021`, `MOVZ W1, #0x8001, LSL #16`. -/
theorem fetch_load_1024 : fetch loadMemory 0x1024#64 = some 0x52b00021#32 := by
  simp only [aarch64_image]
  decide

/-- `1f 20 03 d5` at `0x1028` is `0xd503201f`, `NOP`. -/
theorem fetch_load_1028 : fetch loadMemory 0x1028#64 = some 0xd503201f#32 := by
  simp only [aarch64_image]
  decide

/-- `1f 24 03 d5` at `0x102c` is `0xd503241f`, the hint word of BTI. -/
theorem fetch_load_102c : fetch loadMemory 0x102c#64 = some 0xd503241f#32 := by
  simp only [aarch64_image]
  decide

/-- `21 1c 40 38` at `0x1030` is `0x38401c21`, `LDRB W1, [X1, #1]!`. -/
theorem fetch_load_1030 : fetch loadMemory 0x1030#64 = some 0x38401c21#32 := by
  simp only [aarch64_image]
  decide

/-! ## LDRB

A step that loads is rewritten with `MState.step_of_fetch_decode` and then with the
equation for the load that succeeds (`Instr.exec_ldrb_offset_of_load` and the two others),
whose hypothesis about the byte is a fact about `loadMemory`; what is left holds by `rfl`.
A step whose load fails is the equation for the failed load. Each expected state is the
start state with 64-bit writes of literals. -/

/-- `LDRB W1, [X0]` with X0 = `0x2001`: the byte there is `ff`. X1, which held
`0xA5A5A5A5_A5A5A501`, becomes `0x00000000_000000FF`: the byte is zero-extended, not
sign-extended, and nothing of the old value is left. Nothing else changes but the PC,
which moves from `0x1000` to `0x1004`. -/
theorem step_ldrb_offset :
    (⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64, loadMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0xFF#64).setPC 0x1004#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1000 decode_39400001 (by decide) nofun,
    Instr.exec_ldrb_offset_of_load (byte := 0xFF#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB W2, [X1, #1]!` with X1 = `0x2000`: pre-index. The address is `0x2000 + 1`, where
the byte is `ff`, so X2 = `0xFF`; then X1 gets that address, `0x2001`. The PC moves from
`0x1004` to `0x1008`. -/
theorem step_ldrb_pre :
    (⟨(loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x2000#64, loadMemory⟩ : MState).step =
      .retired ⟨((((loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x2000#64).writeX .w64 2
        0xFF#64).writeX .w64 1 0x2001#64).setPC 0x1008#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1004 decode_38401c22 (by decide) nofun,
    Instr.exec_ldrb_pre_of_load (byte := 0xFF#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB W2, [X1], #1` with X1 = `0x2000`: post-index. The address is `0x2000` itself,
where the byte is `68`, so X2 = `0x68`; then X1 gets `0x2000 + 1 = 0x2001`. The same
registers and the same offset as in `step_ldrb_pre` give another byte. The PC moves from
`0x1008` to `0x100c`. -/
theorem step_ldrb_post :
    (⟨(loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x2000#64, loadMemory⟩ : MState).step =
      .retired ⟨((((loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x2000#64).writeX .w64 2
        0x68#64).writeX .w64 1 0x2001#64).setPC 0x100c#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1008 decode_38401422 (by decide) nofun,
    Instr.exec_ldrb_post_of_load (byte := 0x68#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB W0, [SP]` with SP = `0x8000`, a multiple of 16: register 31 as the base is the
stack pointer, and the byte at `0x8000` is `3c`, so X0 = `0x3C`. Read as the zero register
the base would be address 0, where nothing is mapped. The PC moves from `0x100c` to
`0x1010`. -/
theorem step_ldrb_sp :
    (⟨loadCore 0x8000#64 0x100c#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x8000#64 0x100c#64).writeX .w64 0 0x3C#64).setPC 0x1010#64,
        loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_100c decode_394003e0 (by decide) (by decide),
    Instr.exec_ldrb_offset_of_load (byte := 0x3C#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- The same word with SP = `0x7ff8`, whose bits 3:0 are `1000`: the stack pointer is
misaligned, and the outcome is `unsupported` with the word. The byte at `0x7ff8` is
readable (`c3`), so the cause is the alignment alone. -/
theorem step_ldrb_sp_misaligned :
    (⟨loadCore 0x7ff8#64 0x100c#64, loadMemory⟩ : MState).step = .unsupported 0x394003e0#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_load_100c decode_394003e0 rfl (by decide)

/-- `LDRB W0, [SP], #1` with SP = `0x8000`: post-index with the stack pointer as the base.
X0 = `0x3C`, the byte at `0x8000`, and the stack pointer becomes `0x8001`: the writeback
goes to SP, not to the zero register. The PC moves from `0x1010` to `0x1014`. -/
theorem step_ldrb_sp_post :
    (⟨loadCore 0x8000#64 0x1010#64, loadMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x8000#64 0x1010#64).writeX .w64 0 0x3C#64).writeSP .w64
        0x8001#64).setPC 0x1014#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1010 decode_384017e0 (by decide) (by decide),
    Instr.exec_ldrb_post_of_load (byte := 0x3C#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB W0, [SP]` with SP = `0x8001`, the value `step_ldrb_sp_post` leaves: the load
that wrote a misaligned address back to SP retired, and the next load from SP is
`unsupported`. The byte at `0x8001` is readable (`99`). -/
theorem step_ldrb_sp_after_post :
    (⟨loadCore 0x8001#64 0x100c#64, loadMemory⟩ : MState).step = .unsupported 0x394003e0#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_load_100c decode_394003e0 rfl (by decide)

/-- `LDRB W0, [SP, #2048]` with SP = `0x8000`: the stack pointer is aligned, and the
address `0x8000 + 0x800 = 0x8800` lies in no region. The outcome is `dataFault`. -/
theorem step_ldrb_sp_unmapped :
    (⟨loadCore 0x8000#64 0x1014#64, loadMemory⟩ : MState).step = .dataFault := by
  rw [MState.step_of_fetch_decode fetch_load_1014 decode_396003e0 (by decide) (by decide)]
  exact Instr.exec_ldrb_offset_of_fault _ (by simp only [aarch64_image]; decide)

/-- The same word with SP = `0x7ff8`: the stack pointer is misaligned, and the address
`0x7ff8 + 0x800 = 0x87f8` lies in no region either. The outcome is `unsupported`, not
`dataFault`: the SP alignment check comes before the read (priority 42 before priority 45
in R_ZFGJP, Arm ARM D1.4.5.6, p. D1-7236). -/
theorem step_ldrb_sp_misaligned_unmapped :
    (⟨loadCore 0x7ff8#64 0x1014#64, loadMemory⟩ : MState).step = .unsupported 0x396003e0#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_load_1014 decode_396003e0 rfl (by decide)

/-- `LDRB W1, [X0]` with X0 = `0x2001` and SP = `0x7ff8`, misaligned: the step retires as
in `step_ldrb_offset`. The base register is not 31, so the stack pointer is not looked at;
it stays `0x7ff8`. -/
theorem step_ldrb_offset_sp_misaligned :
    (⟨(loadCore 0x7ff8#64 0x1000#64).writeX .w64 0 0x2001#64, loadMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff8#64 0x1000#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0xFF#64).setPC 0x1004#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1000 decode_39400001 (by decide) nofun,
    Instr.exec_ldrb_offset_of_load (byte := 0xFF#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB WZR, [X0]` with X0 = `0x2001` and SP = `0x7ff8`, misaligned: the step retires,
and only the PC changes, from `0x1018` to `0x101c`. Register 31 as the target is the zero
register, so the loaded byte is dropped; and the guard for the stack pointer is about the
base register `Rn`, not about the target `Rt`. -/
theorem step_ldrb_zr :
    (⟨(loadCore 0x7ff8#64 0x1018#64).writeX .w64 0 0x2001#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x1018#64).writeX .w64 0 0x2001#64).setPC 0x101c#64,
        loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1018 decode_3940001f (by decide) nofun,
    Instr.exec_ldrb_offset_of_load (byte := 0xFF#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB WZR, [X0]` with X0 = `0x3000`, in the region that may be written and not read:
`dataFault`. The read is done although its result would be dropped. -/
theorem step_ldrb_zr_not_readable :
    (⟨(loadCore 0x8000#64 0x1018#64).writeX .w64 0 0x3000#64, loadMemory⟩ : MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_load_1018 decode_3940001f (by decide) nofun]
  exact Instr.exec_ldrb_offset_of_fault _ (by simp only [aarch64_image]; decide)

/-- `LDRB WZR, [X0]` with X0 = `0x4000`, an address in no region: `dataFault`. -/
theorem step_ldrb_zr_unmapped :
    (⟨(loadCore 0x8000#64 0x1018#64).writeX .w64 0 0x4000#64, loadMemory⟩ : MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_load_1018 decode_3940001f (by decide) nofun]
  exact Instr.exec_ldrb_offset_of_fault _ (by simp only [aarch64_image]; decide)

/-- `LDRB W1, [X0]` with X0 = `0x3000`: the bytes there have values (`11`) and the region
may be written, but not read. The outcome is `dataFault`: a load needs read permission. -/
theorem step_ldrb_not_readable :
    (⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x3000#64, loadMemory⟩ : MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_load_1000 decode_39400001 (by decide) nofun]
  exact Instr.exec_ldrb_offset_of_fault _ (by simp only [aarch64_image]; decide)

/-- `LDRB W2, [X1, #1]!` with X1 = `0x200f`, the last byte of the data region: pre-index
reads at `0x200f + 1 = 0x2010`, which lies in no region. The outcome is `dataFault`. -/
theorem step_ldrb_pre_unmapped :
    (⟨(loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x200f#64, loadMemory⟩ : MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_load_1004 decode_38401c22 (by decide) nofun]
  exact Instr.exec_ldrb_pre_of_fault _ (by simp only [aarch64_image]; decide)

/-- `LDRB W2, [X1], #1` with the same X1 = `0x200f`: post-index reads at `0x200f` itself,
where the byte is `0c`, and retires: X2 = `0x0C`, and X1 becomes `0x2010`, an address that
is not mapped; it is written back and not read. The PC moves from `0x1008` to `0x100c`. -/
theorem step_ldrb_post_last_byte :
    (⟨(loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x200f#64, loadMemory⟩ : MState).step =
      .retired ⟨((((loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x200f#64).writeX .w64 2
        0x0C#64).writeX .w64 1 0x2010#64).setPC 0x100c#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1008 decode_38401422 (by decide) nofun,
    Instr.exec_ldrb_post_of_load (byte := 0x0C#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- The word `38401c21` at `0x1030`, `LDRB W1, [X1, #1]!` with X1 = `0x2000`: writeback
with the base register as the target, which is CONSTRAINED UNPREDICTABLE. `decode` gives
`none` for it, and the outcome is `unsupported` with the word. -/
theorem step_ldrb_overlap_unsupported :
    (⟨(loadCore 0x8000#64 0x1030#64).writeX .w64 1 0x2000#64, loadMemory⟩ : MState).step =
      .unsupported 0x38401c21#32 :=
  MState.step_unsupported_of_decode_none fetch_load_1030 decode_38401c21

/-! ## CBZ and CBNZ -/

/-- `CBZ W1` with `imm19 = 6` and X1 = 0: the register is zero, so the branch is taken.
The PC moves from `0x101c` to `0x101c + 24 = 0x1034`: the offset is added to the address
of the CBZ itself. Nothing else changes; the stack pointer `0x7ff8` is not looked at. -/
theorem step_cbz_taken :
    (⟨(loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x0#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x0#64).setPC 0x1034#64,
        loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_101c decode_340000c1 (by decide) nofun]
  rfl

/-- The same `CBZ W1` with X1 = `0xDEADBEEF_00000000`: the 32-bit form tests bits 31:0
only, which are zero, so the branch is taken to `0x1034` although X1 is not zero. -/
theorem step_cbz_taken_upper :
    (⟨(loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0xDEADBEEF00000000#64, loadMemory⟩ :
        MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0xDEADBEEF00000000#64).setPC
        0x1034#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_101c decode_340000c1 (by decide) nofun]
  rfl

/-- The same `CBZ W1` with X1 = 1: the register is not zero, so the branch is not taken.
The PC moves from `0x101c` to `0x1020`, the next instruction. -/
theorem step_cbz_not_taken :
    (⟨(loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x1#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x1#64).setPC 0x1020#64,
        loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_101c decode_340000c1 (by decide) nofun]
  rfl

/-- `CBNZ W2` with `imm19 = 0x7FFFF` and X2 = `0x61`: the register is not zero, so the
branch is taken. `0x7FFFF` is `-1` as a signed 19-bit number, the offset is `-4`, and the
PC moves from `0x1020` back to `0x101c`. -/
theorem step_cbnz_taken :
    (⟨(loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x61#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x61#64).setPC 0x101c#64,
        loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1020 decode_35ffffe2 (by decide) nofun]
  rfl

/-- The same `CBNZ W2` with X2 = 0: the branch is not taken, and the PC moves from
`0x1020` to `0x1024`. -/
theorem step_cbnz_not_taken :
    (⟨(loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x0#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x0#64).setPC 0x1024#64,
        loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1020 decode_35ffffe2 (by decide) nofun]
  rfl

/-- The same `CBNZ W2` with X2 = `0x00000001_00000000`: bits 31:0 are zero, so for the
32-bit form the register is zero and the branch is not taken, although X2 is not zero. -/
theorem step_cbnz_not_taken_upper :
    (⟨(loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x100000000#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x100000000#64).setPC
        0x1024#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1020 decode_35ffffe2 (by decide) nofun]
  rfl

/-! ## MOVZ and NOP -/

/-- `MOVZ W1, #0x8001, LSL #16` with X1 = `0xDEADBEEF_DEADBEEF`: the immediate is placed at
bits 31:16, `0x8001 * 2^16 = 0x80010000`, and every other bit of X1 is zero:
`0x00000000_80010000`. Bit 31 is set and bits 63:32 are still zero: the 32-bit write does
not extend the sign. The PC moves from `0x1024` to `0x1028`. -/
theorem step_movz :
    (⟨(loadCore 0x7ff8#64 0x1024#64).writeX .w64 1 0xDEADBEEFDEADBEEF#64, loadMemory⟩ :
        MState).step =
      .retired ⟨(((loadCore 0x7ff8#64 0x1024#64).writeX .w64 1 0xDEADBEEFDEADBEEF#64).writeX
        .w64 1 0x0000000080010000#64).setPC 0x1028#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1024 decode_52b00021 (by decide) nofun]
  rfl

/-- `NOP`: only the PC changes, from `0x1028` to `0x102c`. -/
theorem step_nop :
    (⟨loadCore 0x7ff8#64 0x1028#64, loadMemory⟩ : MState).step =
      .retired ⟨(loadCore 0x7ff8#64 0x1028#64).setPC 0x102c#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1028 decode_d503201f (by decide) nofun]
  rfl

/-- The word `d503241f` at `0x102c`, the hint word of BTI: the model decodes the one hint
word NOP only, so the outcome is `unsupported` with the word. That is "no claim", not a
claim that the word is UNDEFINED. -/
theorem step_hint_unsupported :
    (⟨loadCore 0x8000#64 0x102c#64, loadMemory⟩ : MState).step = .unsupported 0xd503241f#32 :=
  MState.step_unsupported_of_decode_none fetch_load_102c decode_d503241f

/-! ## More loads on the second memory -/

/-- `LDRB W1, [X0]` with X0 = `0x1800`, in the region that may be read and not written:
the byte there is `5a`, and X1 = `0x5A`. A load needs read permission only. -/
theorem step_ldrb_read_only :
    (⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x1800#64, loadMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x1800#64).writeX .w64 1
        0x5A#64).setPC 0x1004#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1000 decode_39400001 (by decide) nofun,
    Instr.exec_ldrb_offset_of_load (byte := 0x5A#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB W1, [X0]` with X0 = `0x1000`, the address of the instruction itself: the code
region is readable as well as executable, so the load succeeds. The byte at `0x1000` is
`01`, the least significant byte of the word `39400001`, and X1 = `0x01`. -/
theorem step_ldrb_from_code :
    (⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x1000#64, loadMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x1000#64).writeX .w64 1
        0x01#64).setPC 0x1004#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1000 decode_39400001 (by decide) nofun,
    Instr.exec_ldrb_offset_of_load (byte := 0x01#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB W0, [SP]` with SP = `0x7ff0`, another multiple of 16: the byte at `0x7ff0` is
`f0`, and X0 = `0xF0`. The guard looks at the stack pointer, not at a fixed address. -/
theorem step_ldrb_sp_low :
    (⟨loadCore 0x7ff0#64 0x100c#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0xF0#64).setPC 0x1010#64,
        loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_100c decode_394003e0 (by decide) (by decide),
    Instr.exec_ldrb_offset_of_load (byte := 0xF0#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB W0, [SP], #1` with SP = `0x8001`: the post-index form with a misaligned stack
pointer is `unsupported` too. The byte at `0x8001` is readable (`99`). -/
theorem step_ldrb_sp_post_misaligned :
    (⟨loadCore 0x8001#64 0x1010#64, loadMemory⟩ : MState).step = .unsupported 0x384017e0#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_load_1010 decode_384017e0 rfl (by decide)

/-! ## The third memory: every form with the stack pointer as the base -/

/-- Every mapped byte of `stackMemory` has a value, and its regions do not overlap. -/
theorem stackMemory_wellFormed : stackMemory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- `e0 0f 41 38` at `0x1000` of `stackMemory` is `0x38410fe0`, `LDRB W0, [SP, #16]!`. -/
theorem fetch_stack_1000 : fetch stackMemory 0x1000#64 = some 0x38410fe0#32 := by
  simp only [aarch64_image]
  decide

/-- `e0 17 40 39` at `0x1004` is `0x394017e0`, `LDRB W0, [SP, #5]`. -/
theorem fetch_stack_1004 : fetch stackMemory 0x1004#64 = some 0x394017e0#32 := by
  simp only [aarch64_image]
  decide

/-- `01 00 40 39` at `0x1008` is `0x39400001`, `LDRB W1, [X0]`. -/
theorem fetch_stack_1008 : fetch stackMemory 0x1008#64 = some 0x39400001#32 := by
  simp only [aarch64_image]
  decide

/-- The four bytes at `0x3000`, which may be executed and not read, are fetched: the word
`0xd65f03c0`. So the bytes are there, and a load from them fails for the permission
alone. -/
theorem fetch_stack_3000 : fetch stackMemory 0x3000#64 = some 0xd65f03c0#32 := by
  simp only [aarch64_image]
  decide

/-- `LDRB W0, [SP, #16]!` with SP = `0x7ff0`: pre-index with the stack pointer as the
base. The stack pointer is a multiple of 16; the address is `0x7ff0 + 16 = 0x8000`, where
the byte is `3c`. X0 = `0x3C`, the stack pointer becomes `0x8000`, and the PC moves from
`0x1000` to `0x1004`. -/
theorem step_ldrb_sp_pre :
    (⟨loadCore 0x7ff0#64 0x1000#64, stackMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x3C#64).writeSP .w64
        0x8000#64).setPC 0x1004#64, stackMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_stack_1000 decode_38410fe0 (by decide) (by decide),
    Instr.exec_ldrb_pre_of_load (byte := 0x3C#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- The same word with SP = `0x7ff8`: the stack pointer is misaligned, and the outcome is
`unsupported` with the word, although the byte at `0x7ff8 + 16 = 0x8008` is readable
(`08`). The pre-index form is guarded as the others are. -/
theorem step_ldrb_sp_pre_misaligned :
    (⟨loadCore 0x7ff8#64 0x1000#64, stackMemory⟩ : MState).step =
      .unsupported 0x38410fe0#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_stack_1000 decode_38410fe0 rfl (by decide)

/-- `LDRB W0, [SP, #5]` with SP = `0x8000`: the stack pointer is a multiple of 16 and the
address `0x8005` is odd. The load is done: X0 = `0x05`, and the PC moves from `0x1004` to
`0x1008`. The guard is about the stack pointer, not about the address. -/
theorem step_ldrb_sp_odd_offset :
    (⟨loadCore 0x8000#64 0x1004#64, stackMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x8000#64 0x1004#64).writeX .w64 0 0x05#64).setPC 0x1008#64,
        stackMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_stack_1004 decode_394017e0 (by decide) (by decide),
    Instr.exec_ldrb_offset_of_load (byte := 0x05#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- The same word with SP = `0x7ffb`: the address `0x7ffb + 5 = 0x8000` is a multiple of
16 and the stack pointer is not. The outcome is `unsupported` with the word: "regardless of
any offset applied by the instruction" (R_RDMXG, Arm ARM D1.4.10.2, p. D1-7259). -/
theorem step_ldrb_sp_odd_misaligned :
    (⟨loadCore 0x7ffb#64 0x1004#64, stackMemory⟩ : MState).step =
      .unsupported 0x394017e0#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_stack_1004 decode_394017e0 rfl (by decide)

/-- `LDRB W1, [X0]` with X0 = `0x3000`, in the region that may be executed and not read:
`dataFault`. Execute permission does not allow a load; `fetch_stack_3000` fetches the same
bytes. -/
theorem step_ldrb_execute_only :
    (⟨(loadCore 0x8000#64 0x1008#64).writeX .w64 0 0x3000#64, stackMemory⟩ : MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_stack_1008 decode_39400001 (by decide) nofun]
  exact Instr.exec_ldrb_offset_of_fault _ (by simp only [aarch64_image]; decide)

/-! ## Branch targets far away, and addresses that wrap -/

/-- `CBZ WZR` with `imm19 = 0x100`, the word `3400201f`, at `0x1000`: the offset is
`4 * 0x100 = 0x400`, and the PC becomes `0x1400`. -/
theorem exec_cbz_far :
    (Instr.compareBranch .w32 .cbz 31 0x100#19).exec ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ =
      .retired ⟨(loadCore 0x8000#64 0x1000#64).setPC 0x1400#64, loadMemory⟩ := rfl

/-- `CBZ XZR` with `imm19 = 0x40000`, the word `b480001f`, at `0x200000`: `0x40000` is the
sign bit alone, `-2^18`, so the offset is `-2^20 = -0x100000`, the largest backward branch,
and the PC becomes `0x100000`. -/
theorem exec_cbz_largest_backward :
    (Instr.compareBranch .w64 .cbz 31 0x40000#19).exec
        ⟨loadCore 0x8000#64 0x200000#64, loadMemory⟩ =
      .retired ⟨(loadCore 0x8000#64 0x200000#64).setPC 0x100000#64, loadMemory⟩ := rfl

/-- `CBNZ X30` with `imm19 = 0x3FFFF`, the word `b57ffffe`, at `0x1000`: X30 holds
`0xA5A5A5A5_A5A5A51E`, which is not zero. The offset is `4 * (2^18 - 1) = 0xffffc`, the
largest forward branch, and the PC becomes `0x1000 + 0xffffc = 0x100ffc`. -/
theorem exec_cbnz_largest_forward :
    (Instr.compareBranch .w64 .cbnz 30 0x3ffff#19).exec
        ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ =
      .retired ⟨(loadCore 0x8000#64 0x1000#64).setPC 0x100ffc#64, loadMemory⟩ := rfl

/-- `CBZ XZR` with `imm19 = 0x7FFFF`, the word `b4ffffff`, at PC 0: the offset is `-4`, and
the target `0 - 4` wraps below zero to `0xFFFFFFFF_FFFFFFFC`. The sum is on 64 bits. -/
theorem exec_cbz_wraps :
    (Instr.compareBranch .w64 .cbz 31 0x7ffff#19).exec ⟨loadCore 0x8000#64 0x0#64, loadMemory⟩ =
      .retired ⟨(loadCore 0x8000#64 0x0#64).setPC 0xFFFFFFFFFFFFFFFC#64, loadMemory⟩ := rfl

/-- `MOVZ X1, #0x8001, LSL #16`, the word `d2b00021`: the 64-bit form with `hw = 1`. X1 =
`0x8001 * 2^16`, which is `0x00000000_80010000`; the PC moves from `0x1000` to `0x1004`. -/
theorem exec_movz_x_shifted :
    (Instr.moveWide .w64 .movz 1 0x8001#16 1#2).exec ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ =
      .retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0000000080010000#64).setPC
        0x1004#64, loadMemory⟩ := rfl

/-- `LDRB W2, [X1, #-1]!`, the word `385ffc22`, with X1 = 0, in the first example memory:
the address `0 - 1` wraps to `0xFFFFFFFF_FFFFFFFF`, the last byte of the address space,
which is mapped and readable there and holds `d6`. X2 = `0xD6`, and X1 becomes
`0xFFFFFFFF_FFFFFFFF`. The address is added on 64 bits. -/
theorem exec_ldrb_pre_wraps :
    (Instr.loadStoreImm .ldrb 2 1 (.preIndex 0x1ff#9)).exec
        ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0#64, memory⟩ =
      .retired ⟨((((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0#64).writeX .w64 2
        0xD6#64).writeX .w64 1 0xFFFFFFFFFFFFFFFF#64).setPC 0x1004#64, memory⟩ := by
  rw [Instr.exec_ldrb_pre_of_load (byte := 0xD6#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-! ## CBZ and LDRB at the last instruction address -/

/-- The word at the last instruction address of `lastLdrbMemory` is `0x39400001`. -/
theorem fetch_lastLdrb :
    fetch lastLdrbMemory 0xFFFFFFFFFFFFFFFC#64 = some 0x39400001#32 := by
  simp only [aarch64_image]
  decide

/-- The word at the last instruction address of `lastLdrbSpMemory` is `0x394003e0`. -/
theorem fetch_lastLdrbSp :
    fetch lastLdrbSpMemory 0xFFFFFFFFFFFFFFFC#64 = some 0x394003e0#32 := by
  simp only [aarch64_image]
  decide

/-- The word at the last instruction address of `lastCbzMemory` is `0xb4ffffff`. -/
theorem fetch_lastCbz :
    fetch lastCbzMemory 0xFFFFFFFFFFFFFFFC#64 = some 0xb4ffffff#32 := by
  simp only [aarch64_image]
  decide

/-- `LDRB W1, [X0]` at the last instruction address, with X0 = `0x2000`, where nothing is
mapped in `lastLdrbMemory`: the outcome is `unsupported` with the word, not `dataFault`.
The guard at the last instruction address comes before the instruction is executed. -/
theorem step_ldrb_last_address :
    (⟨(loadCore 0x8000#64 0xFFFFFFFFFFFFFFFC#64).writeX .w64 0 0x2000#64, lastLdrbMemory⟩ :
        MState).step = .unsupported 0x39400001#32 :=
  MState.step_unsupported_of_last_address fetch_lastLdrb rfl

/-- The load of that step, executed by itself, fails: `Instr.exec` gives `dataFault`. So
`step_ldrb_last_address` is about a load that would fault. -/
theorem exec_ldrb_last_address_faults :
    (Instr.loadStoreImm .ldrb 1 0 (.unsignedOffset 0#12)).exec
        ⟨(loadCore 0x8000#64 0xFFFFFFFFFFFFFFFC#64).writeX .w64 0 0x2000#64, lastLdrbMemory⟩ =
      .dataFault :=
  Instr.exec_ldrb_offset_of_fault _ (by simp only [aarch64_image]; decide)

/-- `LDRB W0, [SP]` at the last instruction address with SP = `0x7ff8`, misaligned: the
outcome is `unsupported` with the word. Both guards apply here, the one for the last
instruction address and the one for the stack pointer; this is the first. -/
theorem step_ldrb_sp_last_address :
    (⟨loadCore 0x7ff8#64 0xFFFFFFFFFFFFFFFC#64, lastLdrbSpMemory⟩ : MState).step =
      .unsupported 0x394003e0#32 :=
  MState.step_unsupported_of_last_address fetch_lastLdrbSp rfl

/-- The same step from the other guard: `MState.step_unsupported_of_sp_misaligned` has no
premise about the PC, and gives the same outcome. -/
theorem step_ldrb_sp_last_address_misaligned :
    (⟨loadCore 0x7ff8#64 0xFFFFFFFFFFFFFFFC#64, lastLdrbSpMemory⟩ : MState).step =
      .unsupported 0x394003e0#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_lastLdrbSp decode_394003e0 rfl (by decide)

/-- `CBZ XZR` at the last instruction address: the outcome is `unsupported` with the word,
although the branch would be taken and would set the PC itself. -/
theorem step_cbz_last_address :
    (⟨loadCore 0x8000#64 0xFFFFFFFFFFFFFFFC#64, lastCbzMemory⟩ : MState).step =
      .unsupported 0xb4ffffff#32 :=
  MState.step_unsupported_of_last_address fetch_lastCbz rfl

/-- The CBZ of that step, executed by itself, is taken: the zero register is zero, and the
PC becomes `0xFFFFFFFF_FFFFFFFC - 4 = 0xFFFFFFFF_FFFFFFF8`. `MState.step` does not call
`Instr.exec` at that address, so this outcome is not the outcome of a step. -/
theorem exec_cbz_last_address_taken :
    (Instr.compareBranch .w64 .cbz 31 0x7ffff#19).exec
        ⟨loadCore 0x8000#64 0xFFFFFFFFFFFFFFFC#64, lastCbzMemory⟩ =
      .retired ⟨(loadCore 0x8000#64 0xFFFFFFFFFFFFFFFC#64).setPC 0xFFFFFFFFFFFFFFF8#64,
        lastCbzMemory⟩ := rfl

/-! ## The fourth memory -/

/-- Every mapped byte of `storeMemory` has a value, and its regions do not overlap. -/
theorem storeMemory_wellFormed : storeMemory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- `00 7d 20 d4` at `0x1000` of `storeMemory` is `0xd4207d00`, `BRK #1000`. -/
theorem fetch_store_1000 : fetch storeMemory 0x1000#64 = some 0xd4207d00#32 := by
  simp only [aarch64_image]
  decide

/-- `e0 43 00 91` at `0x1004` is `0x910043e0`, `ADD X0, SP, #16`. -/
theorem fetch_store_1004 : fetch storeMemory 0x1004#64 = some 0x910043e0#32 := by
  simp only [aarch64_image]
  decide

/-- `ff 43 00 91` at `0x1008` is `0x910043ff`, `ADD SP, SP, #16`. -/
theorem fetch_store_1008 : fetch storeMemory 0x1008#64 = some 0x910043ff#32 := by
  simp only [aarch64_image]
  decide

/-- `01 00 40 f9` at `0x100c` is `0xf9400001`, `LDR X1, [X0]`. -/
theorem fetch_store_100c : fetch storeMemory 0x100c#64 = some 0xf9400001#32 := by
  simp only [aarch64_image]
  decide

/-- `01 00 40 b9` at `0x1010` is `0xb9400001`, `LDR W1, [X0]`. -/
theorem fetch_store_1010 : fetch storeMemory 0x1010#64 = some 0xb9400001#32 := by
  simp only [aarch64_image]
  decide

/-- `1f 00 40 f9` at `0x1014` is `0xf940001f`, `LDR XZR, [X0]`. -/
theorem fetch_store_1014 : fetch storeMemory 0x1014#64 = some 0xf940001f#32 := by
  simp only [aarch64_image]
  decide

/-- `01 00 00 f9` at `0x1018` is `0xf9000001`, `STR X1, [X0]`. -/
theorem fetch_store_1018 : fetch storeMemory 0x1018#64 = some 0xf9000001#32 := by
  simp only [aarch64_image]
  decide

/-- `01 00 00 b9` at `0x101c` is `0xb9000001`, `STR W1, [X0]`. -/
theorem fetch_store_101c : fetch storeMemory 0x101c#64 = some 0xb9000001#32 := by
  simp only [aarch64_image]
  decide

/-- `1f 00 00 f9` at `0x1020` is `0xf900001f`, `STR XZR, [X0]`. -/
theorem fetch_store_1020 : fetch storeMemory 0x1020#64 = some 0xf900001f#32 := by
  simp only [aarch64_image]
  decide

/-- `fe 0f 1f f8` at `0x1024` is `0xf81f0ffe`, `STR X30, [SP, #-16]!`. -/
theorem fetch_store_1024 : fetch storeMemory 0x1024#64 = some 0xf81f0ffe#32 := by
  simp only [aarch64_image]
  decide

/-- `fe 07 41 f8` at `0x1028` is `0xf84107fe`, `LDR X30, [SP], #16`. -/
theorem fetch_store_1028 : fetch storeMemory 0x1028#64 = some 0xf84107fe#32 := by
  simp only [aarch64_image]
  decide

/-- `01 84 40 f8` at `0x102c` is `0xf8408401`, `LDR X1, [X0], #8`. -/
theorem fetch_store_102c : fetch storeMemory 0x102c#64 = some 0xf8408401#32 := by
  simp only [aarch64_image]
  decide

/-- `01 04 40 f9` at `0x1030` is `0xf9400401`, `LDR X1, [X0, #8]`. -/
theorem fetch_store_1030 : fetch storeMemory 0x1030#64 = some 0xf9400401#32 := by
  simp only [aarch64_image]
  decide

/-- `01 08 40 b9` at `0x1034` is `0xb9400801`, `LDR W1, [X0, #8]`. -/
theorem fetch_store_1034 : fetch storeMemory 0x1034#64 = some 0xb9400801#32 := by
  simp only [aarch64_image]
  decide

/-- `e1 07 00 f9` at `0x1038` is `0xf90007e1`, `STR X1, [SP, #8]`. -/
theorem fetch_store_1038 : fetch storeMemory 0x1038#64 = some 0xf90007e1#32 := by
  simp only [aarch64_image]
  decide

/-- `20 04 00 11` at `0x103c` is `0x11000420`, `ADD W0, W1, #1`. -/
theorem fetch_store_103c : fetch storeMemory 0x103c#64 = some 0x11000420#32 := by
  simp only [aarch64_image]
  decide

/-- `c0 03 5f d6` at `0x3000`, in the region that may be executed and not read, is
`0xd65f03c0`, RET. A fetch needs execute permission only. -/
theorem fetch_store_3000 : fetch storeMemory 0x3000#64 = some 0xd65f03c0#32 := by
  simp only [aarch64_image]
  decide

/-- A step at `0x3000` of `storeMemory`, where the bytes may be executed and not read: the
RET there is fetched and retires, with the PC set to X30 = `0xA5A5A5A5_A5A5A51E`. Nothing
else changes. A load from the same bytes is a `dataFault`. -/
theorem step_ret_execute_only :
    (⟨loadCore 0x7ff0#64 0x3000#64, storeMemory⟩ : MState).step =
      .retired ⟨(loadCore 0x7ff0#64 0x3000#64).setPC 0xA5A5A5A5A5A5A51E#64, storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_3000 decode_d65f03c0 (by decide) nofun]
  rfl

/-! ## BRK -/

/-- `BRK #1000` at `0x1000`: the outcome is `trapped 1000`. It carries the immediate of the
word and no state: nothing is said about the PC or a register after it. -/
theorem step_brk :
    (⟨loadCore 0x7ff0#64 0x1000#64, storeMemory⟩ : MState).step = .trapped 1000#16 := by
  rw [MState.step_of_fetch_decode fetch_store_1000 decode_d4207d00 (by decide) nofun]
  rfl

/-- The PC `0x1002`, inside the BRK word: bits `[1:0]` are `10`, so the outcome is
`fetchFault`, not `trapped`. The bytes there are mapped and executable; the cause is the
alignment. -/
theorem step_brk_misaligned :
    (⟨loadCore 0x7ff0#64 0x1002#64, storeMemory⟩ : MState).step = .fetchFault :=
  MState.step_fetchFault_of_misaligned (by decide)

/-- The word at the last instruction address of `lastBrkMemory` is `0xd4207d00`. -/
theorem fetch_lastBrk :
    fetch lastBrkMemory 0xFFFFFFFFFFFFFFFC#64 = some 0xd4207d00#32 := by
  simp only [aarch64_image]
  decide

/-- `BRK #1000` at the last instruction address: the outcome is `unsupported` with the
word, not `trapped 1000`. At that address every fetched word gives `unsupported`. -/
theorem step_brk_last_address :
    (⟨loadCore 0x7ff0#64 0xFFFFFFFFFFFFFFFC#64, lastBrkMemory⟩ : MState).step =
      .unsupported 0xd4207d00#32 :=
  MState.step_unsupported_of_last_address fetch_lastBrk rfl

/-- The word at `0xFFFFFFFFFFFFFFF8` of `nearLastBrkMemory` is `0xd4207d00`. -/
theorem fetch_nearLastBrk :
    fetch nearLastBrkMemory 0xFFFFFFFFFFFFFFF8#64 = some 0xd4207d00#32 := by
  simp only [aarch64_image]
  decide

/-- The same `BRK #1000` one instruction before the last instruction address, at
`0xFFFFFFFFFFFFFFF8`: the outcome is `trapped 1000`. The guard is for the one address
`0xFFFFFFFFFFFFFFFC`. -/
theorem step_brk_near_last :
    (⟨loadCore 0x7ff0#64 0xFFFFFFFFFFFFFFF8#64, nearLastBrkMemory⟩ : MState).step =
      .trapped 1000#16 := by
  rw [MState.step_of_fetch_decode fetch_nearLastBrk decode_d4207d00 (by decide) nofun]
  rfl

/-! ## ADD (immediate) -/

/-- `ADD X0, SP, #16` with SP = `0x7ff0`: register 31 as the source is the stack pointer,
so X0 = `0x7ff0 + 16 = 0x8000`. With 31 as the zero register X0 would be 16. The PC moves
from `0x1004` to `0x1008`; nothing else changes. -/
theorem step_add_x0_sp :
    (⟨loadCore 0x7ff0#64 0x1004#64, storeMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff0#64 0x1004#64).writeX .w64 0 0x8000#64).setPC 0x1008#64,
        storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1004 decode_910043e0 (by decide) nofun]
  rfl

/-- `ADD SP, SP, #16` with SP = `0x7ff0`: register 31 as the destination is the stack
pointer too, so SP = `0x8000`, and no X register changes. The PC moves from `0x1008` to
`0x100c`. -/
theorem step_add_sp_sp :
    (⟨loadCore 0x7ff0#64 0x1008#64, storeMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff0#64 0x1008#64).writeSP .w64 0x8000#64).setPC 0x100c#64,
        storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1008 decode_910043ff (by decide) nofun]
  rfl

/-- The same `ADD SP, SP, #16` with SP = `0x7ff8`, which is not a multiple of 16: the step
retires with SP = `0x7ff8 + 16 = 0x8008`. ADD (immediate) has no `CheckSPAlignment()`, so
there is no guard for it; a load from that stack pointer would be `unsupported`. -/
theorem step_add_sp_sp_misaligned :
    (⟨loadCore 0x7ff8#64 0x1008#64, storeMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x1008#64).writeSP .w64 0x8008#64).setPC 0x100c#64,
        storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1008 decode_910043ff (by decide) nofun]
  rfl

/-- `ADD W0, W1, #1` with X1 = `0x00000001_FFFFFFFF`: the 32-bit form reads bits 31:0 of
X1, `0xFFFFFFFF`; the sum `0xFFFFFFFF + 1` wraps to 0 at 32 bits, and bits 63:32 of X0
become zero, so X0 = 0. A 64-bit ADD would give `0x00000002_00000000`. The flags stay
N=1 Z=0 C=1 V=0; ADDS would give N=0 Z=1 C=1 V=0. The PC moves from `0x103c` to
`0x1040`. -/
theorem step_add_w :
    (⟨(loadCore 0x7ff0#64 0x103c#64).writeX .w64 1 0x00000001FFFFFFFF#64, storeMemory⟩ :
        MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x103c#64).writeX .w64 1 0x00000001FFFFFFFF#64).writeX
        .w64 0 0x0#64).setPC 0x1040#64, storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_103c decode_11000420 (by decide) nofun]
  rfl

/-- `ADD X0, X0, #1, LSL #12`, the word `91400400`, executed in a state with X0 =
`0xA5A5A5A5_A5A5A500`: `imm12 = 1` with the shift, so 4096 = `0x1000` is added and X0 =
`0xA5A5A5A5_A5A5B500`. The word is not in the code of `storeMemory`, so this is
`Instr.exec` on the decoded instruction, not a whole step. -/
theorem exec_add_shifted :
    (Instr.addSubImm .w64 .add 0 0 1#12 true).exec ⟨loadCore 0x7ff0#64 0x1000#64, storeMemory⟩ =
      .retired ⟨((loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0xA5A5A5A5A5A5B500#64).setPC
        0x1004#64, storeMemory⟩ := rfl

/-- `ADD WSP, WSP, #1`, the word `110007ff`, executed with SP = `0x00000001_00007ff0`, a
value above 4 GiB: the 32-bit form reads bits 31:0 of SP, `0x00007ff0`, adds 1, and writes
SP with the result zero-extended. SP = `0x00000000_00007ff1`: its upper half becomes zero.
No X register changes. `Instr.exec` on the decoded instruction, not a whole step. -/
theorem exec_add_wsp :
    (Instr.addSubImm .w32 .add 31 31 1#12 false).exec
        ⟨loadCore 0x0000000100007ff0#64 0x1000#64, storeMemory⟩ =
      .retired ⟨((loadCore 0x0000000100007ff0#64 0x1000#64).writeSP .w64 0x7ff1#64).setPC
        0x1004#64, storeMemory⟩ := rfl

/-! ## LDR (immediate)

The four or eight bytes are read lowest byte first. The value in each `…_of_load` rewrite
is given at the data size (`#64` or `#32`), and the fact about the memory is proved by the
recipe after `loadWidth` is unfolded. -/

/-- `LDR X1, [X0]` with X0 = `0x2000`: the eight bytes `11 22 33 44 55 66 77 88` at `0x2000`,
lowest byte first, are the value `0x88776655_44332211`. X1 gets it, and the PC moves from
`0x100c` to `0x1010`. Nothing else changes. -/
theorem step_ldr_x :
    (⟨(loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0x2000#64, storeMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x8877665544332211#64).setPC 0x1010#64,
        storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_100c decode_f9400001 (by decide) nofun,
    Instr.exec_ldr_offset_of_load (value := 0x8877665544332211#64) _
      (by simp only [loadWidth, aarch64_image]; decide)]; rfl

/-- `LDR W1, [X0]` with X0 = `0x2000`: four bytes, `11 22 33 44`, the value `0x44332211`. X1
held `0xA5A5A5A5_A5A5A501`; bits 63:32 become zero, so X1 = `0x00000000_44332211`. The PC
moves from `0x1010` to `0x1014`. -/
theorem step_ldr_w :
    (⟨(loadCore 0x7ff0#64 0x1010#64).writeX .w64 0 0x2000#64, storeMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x1010#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x0000000044332211#64).setPC 0x1014#64,
        storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1010 decode_b9400001 (by decide) nofun,
    Instr.exec_ldr_offset_of_load (value := 0x44332211#32) _
      (by simp only [loadWidth, aarch64_image]; decide)]; rfl

/-- `LDR W1, [X0]` with X0 = `0x2001`, an address that is not a multiple of 4: the access is
performed. The four bytes `22 33 44 55` at `0x2001` give X1 = `0x00000000_55443322`. There
is no alignment fault: the model assumes `SCTLR_EL1.A = 0`. -/
theorem step_ldr_w_unaligned :
    (⟨(loadCore 0x7ff0#64 0x1010#64).writeX .w64 0 0x2001#64, storeMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x1010#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0x0000000055443322#64).setPC 0x1014#64,
        storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1010 decode_b9400001 (by decide) nofun,
    Instr.exec_ldr_offset_of_load (value := 0x55443322#32) _
      (by simp only [loadWidth, aarch64_image]; decide)]; rfl

/-- `LDR X1, [X0, #8]` with X0 = `0x2000`: `imm12 = 1`, scaled by the eight bytes of the
access, so the address is `0x2008`. The bytes `99 aa bb cc dd ee ff 00` there give X1 =
`0x00ffeedd_ccbbaa99`. With the offset not scaled the load would be at `0x2001`. -/
theorem step_ldr_x_scaled :
    (⟨(loadCore 0x7ff0#64 0x1030#64).writeX .w64 0 0x2000#64, storeMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x1030#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x00ffeeddccbbaa99#64).setPC 0x1034#64,
        storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1030 decode_f9400401 (by decide) nofun,
    Instr.exec_ldr_offset_of_load (value := 0x00ffeeddccbbaa99#64) _
      (by simp only [loadWidth, aarch64_image]; decide)]; rfl

/-- `LDR W1, [X0, #8]` with X0 = `0x2000`: `imm12 = 2`, scaled by the four bytes of the access,
so the address is `0x2008` again. The bytes `99 aa bb cc` give X1 = `0x00000000_ccbbaa99`. -/
theorem step_ldr_w_scaled :
    (⟨(loadCore 0x7ff0#64 0x1034#64).writeX .w64 0 0x2000#64, storeMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x1034#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x00000000ccbbaa99#64).setPC 0x1038#64,
        storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1034 decode_b9400801 (by decide) nofun,
    Instr.exec_ldr_offset_of_load (value := 0xccbbaa99#32) _
      (by simp only [loadWidth, aarch64_image]; decide)]; rfl

/-- `LDR XZR, [X0]` with X0 = `0x3800`, bytes that may be written and not read: the outcome is
`dataFault`, although the value would be discarded. The load into the zero register still
reads. -/
theorem step_ldr_zr_not_readable :
    (⟨(loadCore 0x7ff0#64 0x1014#64).writeX .w64 0 0x3800#64, storeMemory⟩ : MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_store_1014 decode_f940001f (by decide) nofun]
  exact Instr.exec_ldr_offset_of_fault _ (by simp only [loadWidth, aarch64_image]; decide)

/-- `LDR X1, [X0]` with X0 = `0xFFFFFFFF_FFFFFFFC`: the eight bytes would pass `2^64`. The
first four are mapped and readable; the other four do not exist. The outcome is
`dataFault`. -/
theorem step_ldr_x_wraps :
    (⟨(loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0xFFFFFFFFFFFFFFFC#64, storeMemory⟩ :
        MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_store_100c decode_f9400001 (by decide) nofun]
  exact Instr.exec_ldr_offset_of_fault _ (by simp only [loadWidth, aarch64_image]; decide)

/-- `LDR W1, [X0]` at the same address `0xFFFFFFFF_FFFFFFFC`: the four bytes `05 06 07 08` end
exactly at `2^64` and load. X1 = `0x00000000_08070605`. -/
theorem step_ldr_w_last :
    (⟨(loadCore 0x7ff0#64 0x1010#64).writeX .w64 0 0xFFFFFFFFFFFFFFFC#64, storeMemory⟩ :
        MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x1010#64).writeX .w64 0 0xFFFFFFFFFFFFFFFC#64).writeX .w64 1
        0x0000000008070605#64).setPC 0x1014#64,
        storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1010 decode_b9400001 (by decide) nofun,
    Instr.exec_ldr_offset_of_load (value := 0x08070605#32) _
      (by simp only [loadWidth, aarch64_image]; decide)]; rfl

/-- `LDR X30, [SP], #16` with SP = `0x7ff0`, a multiple of 16: post-index reads at the stack
pointer itself, the bytes `f0 f1 … f7`, so X30 = `0xf7f6f5f4_f3f2f1f0`; then SP becomes
`0x7ff0 + 16 = 0x8000`. The PC moves from `0x1028` to `0x102c`. -/
theorem step_ldr_post_sp :
    (⟨loadCore 0x7ff0#64 0x1028#64, storeMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x1028#64).writeX .w64 30 0xf7f6f5f4f3f2f1f0#64).writeSP .w64
        0x8000#64).setPC 0x102c#64,
        storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1028 decode_f84107fe (by decide) (by decide),
    Instr.exec_ldr_post_of_load (value := 0xf7f6f5f4f3f2f1f0#64) _
      (by simp only [loadWidth, aarch64_image]; decide)]; rfl

/-- The same `LDR X30, [SP], #16` with SP = `0x7ff8`, not a multiple of 16: the outcome is
`unsupported` with the word. The bytes at `0x7ff8` are mapped and readable; the cause is
the stack pointer. -/
theorem step_ldr_post_sp_misaligned :
    (⟨loadCore 0x7ff8#64 0x1028#64, storeMemory⟩ : MState).step =
      .unsupported 0xf84107fe#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_store_1028 decode_f84107fe rfl (by decide)

/-- `LDR X1, [X0], #8` with X0 = `0x2000`: post-index reads at `0x2000`, so X1 =
`0x88776655_44332211`; then X0 becomes `0x2008`. The offset 8 is `imm9` in bytes; it is not
scaled. -/
theorem step_ldr_post :
    (⟨(loadCore 0x7ff0#64 0x102c#64).writeX .w64 0 0x2000#64, storeMemory⟩ : MState).step =
      .retired ⟨((((loadCore 0x7ff0#64 0x102c#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x8877665544332211#64).writeX .w64 0 0x2008#64).setPC 0x1030#64,
        storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_102c decode_f8408401 (by decide) nofun,
    Instr.exec_ldr_post_of_load (value := 0x8877665544332211#64) _
      (by simp only [loadWidth, aarch64_image]; decide)]; rfl

/-- `LDR XZR, [X0]` with X0 = `0x2000`, bytes that may be read: the load succeeds, the
value goes to the zero register, and the step retires with only the PC changed, from
`0x1014` to `0x1018`. -/
theorem step_ldr_zr :
    (⟨(loadCore 0x7ff0#64 0x1014#64).writeX .w64 0 0x2000#64, storeMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff0#64 0x1014#64).writeX .w64 0 0x2000#64).setPC 0x1018#64,
        storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1014 decode_f940001f (by decide) nofun,
    Instr.exec_ldr_offset_of_load (value := 0x8877665544332211#64) _
      (by simp only [loadWidth, aarch64_image]; decide)]; rfl

/-- The same `LDR XZR, [X0]` with SP = `0x7ff8`, not a multiple of 16: the step still
retires. The guard for the stack pointer looks at the base register, which is X0 here;
register 31 as the target is the zero register. -/
theorem step_ldr_zr_sp_misaligned :
    (⟨(loadCore 0x7ff8#64 0x1014#64).writeX .w64 0 0x2000#64, storeMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x1014#64).writeX .w64 0 0x2000#64).setPC 0x1018#64,
        storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1014 decode_f940001f (by decide) nofun,
    Instr.exec_ldr_offset_of_load (value := 0x8877665544332211#64) _
      (by simp only [loadWidth, aarch64_image]; decide)]; rfl

/-- `LDR X1, [X0]` with X0 = `0x2800`, the region that may be read and not written: the
load succeeds. The bytes `a1 a2 a3 a4 a5 a6 a7 a8` give X1 = `0xa8a7a6a5_a4a3a2a1`. -/
theorem step_ldr_read_only :
    (⟨(loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0x2800#64, storeMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0x2800#64).writeX .w64 1
        0xa8a7a6a5a4a3a2a1#64).setPC 0x1010#64, storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_100c decode_f9400001 (by decide) nofun,
    Instr.exec_ldr_offset_of_load (value := 0xa8a7a6a5a4a3a2a1#64) _
      (by simp only [loadWidth, aarch64_image]; decide)]; rfl

/-- `LDR X1, [X0]` with X0 = `0x2001`, an address that is not a multiple of 8: the access
is performed. The eight bytes `22 33 44 55 66 77 88 99` at `0x2001` give X1 =
`0x99887766_55443322`. -/
theorem step_ldr_x_unaligned :
    (⟨(loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0x2001#64, storeMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0x9988776655443322#64).setPC 0x1010#64, storeMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_100c decode_f9400001 (by decide) nofun,
    Instr.exec_ldr_offset_of_load (value := 0x9988776655443322#64) _
      (by simp only [loadWidth, aarch64_image]; decide)]; rfl

/-- `LDR X1, [X0, #16384]`, the word `f9600001`, executed with X0 = `0xFFFFFFFF_FFFFE000`:
`imm12 = 0x800` has its top bit set and is not signed, so the offset is
`8 × 2048 = 0x4000`, and the sum wraps to the address `0x2000`. X1 = `0x88776655_44332211`.
With `imm12` sign-extended the offset would be `-0x4000` and the address would lie in no
region. The word is not in the code of `storeMemory`, so this is `Instr.exec` on the
decoded instruction, not a whole step. -/
theorem exec_ldr_offset_high :
    (Instr.loadStoreImm (.ldr .w64) 1 0 (.unsignedOffset 0x800#12)).exec
        ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0xFFFFFFFFFFFFE000#64, storeMemory⟩ =
      .retired ⟨(((loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0xFFFFFFFFFFFFE000#64).writeX
        .w64 1 0x8877665544332211#64).setPC 0x1004#64, storeMemory⟩ := by
  rw [Instr.exec_ldr_offset_of_load (value := 0x8877665544332211#64) _
    (by simp only [loadWidth, aarch64_image]; decide)]
  rfl

/-- `LDR X1, [X0, #8]!`, the word `f8408c01`, executed with X0 = `0x1ff8`: pre-index reads
at the base plus the offset, `0x2000`, not at the base. The base `0x1ff8` lies in no region
of `storeMemory` (the code ends at `0x1040` and the data begins at `0x2000`), so a load at
the base would fault. X1 = `0x88776655_44332211`, and X0 becomes `0x2000`. `Instr.exec` on
the decoded instruction, not a whole step. -/
theorem exec_ldr_pre_base_unmapped :
    (Instr.loadStoreImm (.ldr .w64) 1 0 (.preIndex 8#9)).exec
        ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x1ff8#64, storeMemory⟩ =
      .retired ⟨((((loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x1ff8#64).writeX .w64 1
        0x8877665544332211#64).writeX .w64 0 0x2000#64).setPC 0x1004#64, storeMemory⟩ := by
  rw [Instr.exec_ldr_pre_of_load (value := 0x8877665544332211#64) _
    (by simp only [loadWidth, aarch64_image]; decide)]
  rfl

/-- `LDR W2, [X1, #-4]!`, the word `b85fcc22`, executed with X1 = `0x2008`: `imm9 = 0x1FC`
is `-4`, so the four bytes `55 66 77 88` at `0x2004` are read. X2 = `0x00000000_88776655`,
and X1 becomes `0x2004`. `Instr.exec` on the decoded instruction, not a whole step. -/
theorem exec_ldr_w_pre_negative :
    (Instr.loadStoreImm (.ldr .w32) 2 1 (.preIndex 0x1fc#9)).exec
        ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 1 0x2008#64, storeMemory⟩ =
      .retired ⟨((((loadCore 0x7ff0#64 0x1000#64).writeX .w64 1 0x2008#64).writeX .w64 2
        0x0000000088776655#64).writeX .w64 1 0x2004#64).setPC 0x1004#64, storeMemory⟩ := by
  rw [Instr.exec_ldr_pre_of_load (value := 0x88776655#32) _
    (by simp only [loadWidth, aarch64_image]; decide)]
  rfl

/-! ## STR (immediate)

The memory after a store is written as the image with the stored bytes in front:
`Image.memory storeRegions ((address, bytes) :: storeImage)`. A lookup in an image takes the
first entry that holds the address, so these are the regions of `storeMemory` with the new
bytes at `address` and every other byte as before. That `store` gives this memory is
`Image.store_memory_eq_some` of `Silmaril.Machine.AArch64.Memory.Image.Thms`. -/

/-- `STR X1, [X0]` with X0 = `0x2000` and X1 = `0x11223344_55667788`: the eight bytes of X1,
lowest byte first, `88 77 66 55 44 33 22 11`, are written at `0x2000`. The memory after the
step is the image with these bytes in front, so every other byte is as before. In the
registers only the PC changes, from `0x1018` to `0x101c`. -/
theorem step_str_x :
    (⟨((loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x1122334455667788#64, storeMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x1122334455667788#64).setPC 0x101c#64,
        Image.memory storeRegions
          ((0x2000, [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]) :: storeImage)⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1018 decode_f9000001 (by decide) nofun]
  exact Instr.exec_str_offset_of_store _ (Image.store_memory_eq_some (by decide))

/-- After that store, a load of the eight bytes at `0x2000` gives the value that was
stored, `0x11223344_55667788`, and the eight bytes after them are as before: a load at
`0x2008` still gives `0x00ffeedd_ccbbaa99`. -/
theorem load_after_str_x :
    load (Image.memory storeRegions
        ((0x2000, [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]) :: storeImage))
        0x2000#64 8 = some 0x1122334455667788#64 ∧
      load (Image.memory storeRegions
        ((0x2000, [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]) :: storeImage))
        0x2008#64 8 = some 0x00ffeeddccbbaa99#64 := by
  simp only [aarch64_image]
  decide

/-- `STR X1, [X0]` with X0 = `0x2800`, the region that may be read and not written: the outcome
is `dataFault`. It has no state, so there is no memory after it. -/
theorem step_str_read_only :
    (⟨(loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x2800#64, storeMemory⟩ : MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_store_1018 decode_f9000001 (by decide) nofun]
  exact Instr.exec_str_offset_of_fault _ (by simp only [storeWidth, aarch64_image]; decide)

/-- `STR X1, [X0]` with X0 = `0x3000`, the bytes that may only be executed: `dataFault`. -/
theorem step_str_execute_only :
    (⟨(loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x3000#64, storeMemory⟩ : MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_store_1018 decode_f9000001 (by decide) nofun]
  exact Instr.exec_str_offset_of_fault _ (by simp only [storeWidth, aarch64_image]; decide)

/-- `STR X1, [X0]` with X0 = `0x200c`: the eight bytes run past the end of the region at
`0x2010`. The first four may be written, the other four lie in no region. The outcome is
`dataFault`, and the first four are not written either: a store is all-or-nothing. -/
theorem step_str_past_end :
    (⟨(loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x200c#64, storeMemory⟩ : MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_store_1018 decode_f9000001 (by decide) nofun]
  exact Instr.exec_str_offset_of_fault _ (by simp only [storeWidth, aarch64_image]; decide)

/-- `STR X1, [X0]` with X0 = `0xFFFFFFFF_FFFFFFFC`: the eight bytes would pass `2^64`. The
outcome is `dataFault`. -/
theorem step_str_x_wraps :
    (⟨(loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0xFFFFFFFFFFFFFFFC#64, storeMemory⟩ :
        MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_store_1018 decode_f9000001 (by decide) nofun]
  exact Instr.exec_str_offset_of_fault _ (by simp only [storeWidth, aarch64_image]; decide)

/-- `STR X1, [X0]` with X0 = `0x3800`, bytes that may be written and not read: the store
succeeds. X1 is `0xA5A5A5A5_A5A5A501`, so the bytes `01 a5 a5 a5 a5 a5 a5 a5` are written.
A store needs write permission only. -/
theorem step_str_write_only :
    (⟨(loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x3800#64, storeMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x3800#64).setPC 0x101c#64,
        Image.memory storeRegions
          ((0x3800, [0x01, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5]) :: storeImage)⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1018 decode_f9000001 (by decide) nofun]
  exact Instr.exec_str_offset_of_store _ (Image.store_memory_eq_some (by decide))

/-- `STR W1, [X0]` with X0 = `0x2000` and X1 = `0x11223344_55667788`: four bytes, those of bits
31:0 of X1, `88 77 66 55`, are written at `0x2000`. The four bytes after them are not
written. The PC moves from `0x101c` to `0x1020`. -/
theorem step_str_w :
    (⟨((loadCore 0x7ff0#64 0x101c#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x1122334455667788#64, storeMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x101c#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x1122334455667788#64).setPC 0x1020#64,
        Image.memory storeRegions
          ((0x2000, [0x88, 0x77, 0x66, 0x55]) :: storeImage)⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_101c decode_b9000001 (by decide) nofun]
  exact Instr.exec_str_offset_of_store _ (Image.store_memory_eq_some (by decide))

/-- After the 32-bit store the four bytes after it are the old ones: the eight bytes at
`0x2000` are `88 77 66 55 55 66 77 88`, the value `0x88776655_55667788`. A store of eight
bytes would have left `0x11223344_55667788` there. -/
theorem load_after_str_w :
    load (Image.memory storeRegions ((0x2000, [0x88, 0x77, 0x66, 0x55]) :: storeImage))
      0x2000#64 8 = some 0x8877665555667788#64 := by
  simp only [aarch64_image]
  decide

/-- `STR W1, [X0]` with X0 = `0x2001`, an address that is not a multiple of 4: the store is
performed, and the bytes `88 77 66 55` are written at `0x2001`. -/
theorem step_str_w_unaligned :
    (⟨((loadCore 0x7ff0#64 0x101c#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0x1122334455667788#64, storeMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x101c#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0x1122334455667788#64).setPC 0x1020#64,
        Image.memory storeRegions
          ((0x2001, [0x88, 0x77, 0x66, 0x55]) :: storeImage)⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_101c decode_b9000001 (by decide) nofun]
  exact Instr.exec_str_offset_of_store _ (Image.store_memory_eq_some (by decide))

/-- `STR XZR, [X0]` with X0 = `0x2000`: eight zero bytes are written. Register 31 as the
register that is stored is the zero register, not the stack pointer `0x7ff0`. -/
theorem step_str_zr :
    (⟨(loadCore 0x7ff0#64 0x1020#64).writeX .w64 0 0x2000#64, storeMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff0#64 0x1020#64).writeX .w64 0 0x2000#64).setPC 0x1024#64,
        Image.memory storeRegions
          ((0x2000, [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]) :: storeImage)⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1020 decode_f900001f (by decide) nofun]
  exact Instr.exec_str_offset_of_store _ (Image.store_memory_eq_some (by decide))

/-- `STR X30, [SP, #-16]!` with SP = `0x7ff0`, a multiple of 16, and X30 =
`0xA5A5A5A5_A5A5A51E`: pre-index writes at `0x7ff0 - 16 = 0x7fe0` the bytes
`1e a5 a5 a5 a5 a5 a5 a5`, and SP becomes `0x7fe0`. The PC moves from `0x1024` to `0x1028`.
-/
theorem step_str_pre_sp :
    (⟨loadCore 0x7ff0#64 0x1024#64, storeMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff0#64 0x1024#64).writeSP .w64 0x7fe0#64).setPC 0x1028#64,
        Image.memory storeRegions
          ((0x7fe0, [0x1e, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5]) :: storeImage)⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1024 decode_f81f0ffe (by decide) (by decide)]
  exact Instr.exec_str_pre_of_store _ (Image.store_memory_eq_some (by decide))

/-- The same `STR X30, [SP, #-16]!` with SP = `0x7ff8`, not a multiple of 16: the outcome is
`unsupported` with the word, which carries no state. The guard is the same for a store as
for a load. -/
theorem step_str_pre_sp_misaligned :
    (⟨loadCore 0x7ff8#64 0x1024#64, storeMemory⟩ : MState).step =
      .unsupported 0xf81f0ffe#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_store_1024 decode_f81f0ffe rfl (by decide)

/-- `STR X30, [SP, #-16]!` with SP = `0x7fe8`, not a multiple of 16: the outcome is
`unsupported` with the word, not `dataFault`, although the address `0x7fe8 - 16 = 0x7fd8`
lies in no region and the store would fail. The guard for the stack pointer comes before
the access. -/
theorem step_str_pre_sp_misaligned_unmapped :
    (⟨loadCore 0x7fe8#64 0x1024#64, storeMemory⟩ : MState).step =
      .unsupported 0xf81f0ffe#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_store_1024 decode_f81f0ffe rfl (by decide)

/-- `STR W2, [X1], #-4`, the word `b81fc422`, executed with X1 = `0x2004` and X2 =
`0xA5A5A5A5_A5A5A502`: post-index writes the four bytes `02 a5 a5 a5` at the base itself,
`0x2004`, and X1 then becomes `0x2004 - 4 = 0x2000`. `Instr.exec` on the decoded
instruction, not a whole step. -/
theorem exec_str_w_post :
    (Instr.loadStoreImm (.str .w32) 2 1 (.postIndex 0x1fc#9)).exec
        ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 1 0x2004#64, storeMemory⟩ =
      .retired ⟨(((loadCore 0x7ff0#64 0x1000#64).writeX .w64 1 0x2004#64).writeX .w64 1
        0x2000#64).setPC 0x1004#64,
        Image.memory storeRegions ((0x2004, [0x02, 0xa5, 0xa5, 0xa5]) :: storeImage)⟩ :=
  Instr.exec_str_post_of_store _ (Image.store_memory_eq_some (by decide))

/-- The memory after the store of `step_str_pre_sp` still holds the code: the word at
`0x1028` is `0xf84107fe`, `LDR X30, [SP], #16`, as before the store. -/
theorem fetch_pushed_1028 :
    fetch (Image.memory storeRegions
      ((0x7fe0, [0x1e, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5]) :: storeImage))
      0x1028#64 = some 0xf84107fe#32 := by
  simp only [aarch64_image]
  decide

/-- `LDR X30, [SP], #16` on the memory after the store of `step_str_pre_sp`, with SP =
`0x7fe0` and X30 set to 0 first: the load reads back the eight bytes that were stored, so
X30 = `0xA5A5A5A5_A5A5A51E`, and SP becomes `0x7ff0` again. The word is fetched from the
memory after the store (`fetch_pushed_1028`); the memory stays that one. -/
theorem step_ldr_post_sp_after_store :
    (⟨(loadCore 0x7fe0#64 0x1028#64).writeX .w64 30 0x0#64,
        Image.memory storeRegions
          ((0x7fe0, [0x1e, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5]) :: storeImage)⟩ :
        MState).step =
      .retired ⟨((((loadCore 0x7fe0#64 0x1028#64).writeX .w64 30 0x0#64).writeX .w64 30
          0xA5A5A5A5A5A5A51E#64).writeSP .w64 0x7ff0#64).setPC 0x102c#64,
        Image.memory storeRegions
          ((0x7fe0, [0x1e, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5]) :: storeImage)⟩ := by
  rw [MState.step_of_fetch_decode fetch_pushed_1028 decode_f84107fe (by decide) (by decide),
    Instr.exec_ldr_post_of_load (value := 0xA5A5A5A5A5A5A51E#64) _
      (by simp only [loadWidth, aarch64_image]; decide)]; rfl

/-- `STR X1, [SP, #8]` with SP = `0x7fe0`: `imm12 = 1`, scaled by 8, so the bytes of X1 =
`0xA5A5A5A5_A5A5A501` are written at `0x7fe8`. SP is the base and is not written. The PC
moves from `0x1038` to `0x103c`. -/
theorem step_str_sp_scaled :
    (⟨loadCore 0x7fe0#64 0x1038#64, storeMemory⟩ : MState).step =
      .retired ⟨(loadCore 0x7fe0#64 0x1038#64).setPC 0x103c#64,
        Image.memory storeRegions
          ((0x7fe8, [0x01, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5]) :: storeImage)⟩ := by
  rw [MState.step_of_fetch_decode fetch_store_1038 decode_f90007e1 (by decide) (by decide)]
  exact Instr.exec_str_offset_of_store _ (Image.store_memory_eq_some (by decide))

end Silmaril.Machine.AArch64.Step.Examples
