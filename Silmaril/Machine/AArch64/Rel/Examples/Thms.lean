module

public import Silmaril.Machine.AArch64.Rel.Thms
public import Silmaril.Machine.AArch64.Rel.Examples.Defs
public import Silmaril.Machine.AArch64.Step.Examples.Defs
public import Silmaril.Machine.AArch64.Step.Examples.Thms

/-!
# AArch64 written as rules: worked examples for one instruction and for a whole step

Outcomes that the rules of `Silmaril.Machine.AArch64.Rel.Defs` allow, and wrong outcomes
that they do not allow: first for `ExecRel`, one decoded instruction, then for `Step`, a
whole step. The states are those of `Silmaril.Machine.AArch64.Step.Examples.Defs`, in some
examples with one or two registers or the stack pointer written first; `ret_accepts_zr` is
for any state. The examples of B.cond and ORR use the states `branch0`, `orr0` and
`orrShift0` of `Silmaril.Machine.AArch64.Rel.Examples.Defs`. Six whole-step examples use
the first three small memories of that module, and the whole-step examples of B.cond and
ORR use its fourth, `branchMemory`. The examples of LDRB, CBZ, CBNZ, MOVZ and NOP use the
states `loadCore` and the memory `loadMemory` of
`Silmaril.Machine.AArch64.Step.Examples.Defs`, and some of them its `stackMemory` and
three of its memories of one word at the last instruction address. The examples of BRK, ADD
(immediate), LDR and STR use `loadCore` and the memory `storeMemory` of that module, and
two of BRK its memories `lastBrkMemory` and `nearLastBrkMemory`. They are evidence for
`ExecRel` and `Step` themselves: no proof here goes through `Instr.exec`, `MState.step`,
`ExecRel.iff_exec` or `Step.iff_step`.

* **RET.** `ret_accepts`, `ret_accepts_far`, `ret_accepts_zr`; `ret_rejects_pc_plus_four`,
  `ret_rejects_fetchFault`.
* **ADDS.** `adds_accepts`, `adds_accepts_other_rd`, `adds_accepts_negative`,
  `adds_accepts_overflow`, `adds_lsr_accepts`; `adds_rejects_upper_kept`,
  `adds_rejects_pc_not_advanced`.
* **SUBS and SUB.** `cmp_accepts`, `subs_accepts`, `sub_accepts`, `subs_accepts_rd`,
  `subs_lsr_accepts`, `sub_w32_accepts`, `sub_asr_accepts`; `cmp_rejects_borrow_carry`.
* **ADD.** `add_lsl_accepts`, `add_lsr_accepts`, `add_asr_accepts`, `add_w32_accepts`,
  `add_zr_accepts`.
* **CSEL.** `csel_holds_accepts`, `csel_else_accepts`, `csel_else_accepts_eq`,
  `csel_holds_accepts_nv`; `csel_rejects_wrong_branch`, `csel_rejects_holds_branch`.
* **CSINV.** `csinv_holds_accepts`, `csinv_else_accepts`, `csinv_else_accepts_rm`,
  `csinv_else_accepts_eq`, `csinv_holds_accepts_nv`, `csinv_zr_accepts_sp`;
  `csinv_rejects_not_left_out`, `csinv_rejects_else_branch`,
  `csinv_rejects_not_left_out_rm`.
* **B.cond.** `blt_taken_accepts`, `blt_taken_accepts_v`, `blt_taken_accepts_far`,
  `blt_not_taken_accepts`, `blt_not_taken_accepts_nv`, `beq_backward_accepts`,
  `ble_taken_accepts_z`, `blt_not_taken_accepts_z`, `ble_taken_accepts_lt`,
  `bgt_not_taken_accepts_z`, `bal_taken_accepts`, `bnv_taken_accepts`;
  `blt_taken_rejects_fallthrough`, `blt_taken_rejects_next_base`,
  `blt_taken_rejects_truncated`, `blt_not_taken_rejects_target`,
  `beq_backward_rejects_zero_extended`, `beq_backward_rejects_not_scaled`,
  `bgt_not_taken_rejects_target`, `bal_rejects_fallthrough`. `blt_taken_pc_only`: every
  outcome that retires has the registers, the stack pointer, the flags and the memory of
  the state before.
* **ORR.** `orr_accepts`, `orr_w32_accepts`, `orr_lsl_accepts`, `orr_lsl_accepts_36`,
  `orr_ror_accepts`, `orr_asr_accepts`, `orr_asr_w32_accepts`, `orr_ror_w32_accepts`,
  `orr_lsr_w32_accepts`, `orr_zr_dest_accepts`, `mov_w_accepts`, `orr_zr_rm_accepts`,
  `mov_x_accepts`; `orr_rejects_and`, `orr_rejects_eor`, `orr_w32_rejects_upper_kept`,
  `orr_lsl_rejects_unshifted`, `orr_ror_rejects_lsr`, `orr_asr_rejects_lsr`,
  `orr_asr_w32_rejects_lsr`, `orr_ror_w32_rejects_sign_extended`, `mov_w_rejects_sp`,
  `orr_zr_rm_rejects_sp`, `orr_rejects_flags_written`. `orr_keeps_flags`: every outcome
  that retires has the flags of the state before.
* **LDRB.** `ldrb_offset_only`, `ldrb_pre_only`, `ldrb_post_only`: for each form, if the
  byte at the address is known, the rules allow one outcome. `ldrb_offset_fault_only`: if
  the load with an unsigned offset fails, they allow `dataFault` only.
  `ldrb_pre_negative_accepts`,
  `ldrb_post_negative_accepts`, `ldrb_post_smallest_accepts`, `ldrb_post_largest_accepts`,
  `ldrb_offset_high_accepts`, `ldrb_offset_largest_accepts`, `ldrb_offset_sp_accepts`,
  `ldrb_pre_sp_accepts`, `ldrb_post_zr_sp_accepts`, `ldrb_pre_zr_sp_accepts`,
  `ldrb_offset_fields_accepts`, `ldrb_offset_same_register_accepts`;
  `ldrb_pre_negative_rejects_dataFault`, `ldrb_offset_high_rejects_signed`.
* **CBZ and CBNZ.** `cbz_zr_accepts`, `cbnz_zr_accepts`, `cbz_x_upper_accepts`,
  `cbz_x_self_accepts`, `cbnz_x_upper_accepts`, `cbnz_w_backward_accepts`,
  `cbnz_x30_accepts`; `cbz_zr_rejects_sp`, `cbz_x_upper_rejects_taken`.
* **MOVZ.** `movz_x_accepts`, `movz_w_accepts`, `movz_w_shifted_accepts`,
  `movz_x_shift32_accepts`, `movz_x_shift48_accepts`, `movz_x_zr_accepts`,
  `movz_w_zr_accepts`, `movz_x_largest_accepts`, `movz_x_bit32_accepts`,
  `movz_x_beef_accepts`, `movz_x_1234_accepts`, `movz_x_zero_accepts`;
  `movz_w_rejects_sign_extended`, `movz_w_shifted_rejects_shift_by_hw`,
  `movz_w_shifted_rejects_sign_extended`, `movz_w_shifted_rejects_upper_kept`.
* **NOP.** `nop_accepts`; `nop_rejects_pc_not_advanced`.
* **Far targets and addresses that wrap.** `cbz_far_accepts`,
  `cbz_largest_backward_accepts`, `cbnz_largest_forward_accepts`, `cbz_wraps_accepts`:
  branch offsets that are not small, the two extreme ones, and a target that wraps below
  zero. `movz_x_shifted_accepts`: the 64-bit MOVZ with `hw = 1`. `ldrb_pre_wraps_accepts`:
  the address of a load wraps below zero.
* **BRK.** `brk_accepts`, `brk_zero_accepts`: the largest and the smallest immediate, in
  any state. `brk_rejects_retired`: no BRK retires, with any next state.
* **ADD (immediate).** `addImm_x_source_accepts`, `addImm_shifted_accepts`,
  `addImm_wsp_accepts`: an X register as the source, the immediate shifted by 12, and the
  32-bit form with the stack pointer in both places; `addImm_shifted_rejects_unshifted`,
  `addImm_sp_dest_rejects_zr`, `addImm_rejects_flags_written`.
* **LDR (immediate).** `ldr_pre_accepts`, `ldr_w_pre_negative_accepts`: pre-index at both
  data sizes, with a positive and a negative offset. `ldr_pre_base_unmapped_accepts`:
  pre-index reads at the base plus the offset, where the base itself is in no region.
  `ldr_offset_high_accepts`: `imm12` with its top bit set is not signed, and the sum
  wraps. `ldr_past_end_accepts`, `ldr_w_last_bytes_accepts`: eight bytes that run past the
  end of a region fault, and four bytes at the same address load.
  `ldr_execute_only_accepts`: bytes that may only be executed. `ldr_pre_fault_accepts`,
  `ldr_post_fault_accepts`: the rules `ldrPreFault` and `ldrPostFault`. `ldr_offset_only`:
  if the value at the address is known, the rules allow one outcome;
  `ldr_scaled_rejects_unscaled` from it.
* **STR (immediate).** `str_w_pre_accepts`, `str_w_post_accepts`: a 32-bit store with
  pre-index and with post-index. `str_pre_unmapped_accepts`, `str_post_fault_accepts`: a
  store that fails with pre-index and with post-index; `str_post_fault_rejects_retired`.
  `str_zr_rejects_sp_stored`.
* **A whole step, accepted outcomes.** `step_accepts_misaligned`,
  `step_accepts_not_executable`, `step_accepts_unmapped_last_address` (`fetchFails`);
  `step_accepts_undecoded`, `step_accepts_undecoded_nonzero` (`decodeRejects`);
  `step_accepts_last_address`, `step_accepts_adds_last_address` (`lastAddress`);
  `step_accepts_adds`, `step_accepts_csinv`, `step_accepts_ret`, `step_accepts_cmp`
  (`executes`).
* **A whole step, wrong outcomes.** `step_rejects_unsupported_misaligned`,
  `step_rejects_retired_last_address`, `step_rejects_other_word`,
  `step_rejects_fetchFault_adds`, `step_rejects_ret_at_adds`,
  `step_rejects_unsupported_adds`, `step_rejects_other_word_last_address`,
  `step_rejects_zero_word`, `step_rejects_retired_adds_last_address`,
  `step_rejects_unsupported_unmapped_last_address`.
* **A whole step, the only outcome.** `step_adds_only`: every outcome the rules allow at
  the ADDS is the expected one, so a wrong outcome is refused whatever part of it is wrong.
* **The small memories.** `fetch_rejectedWord`, `fetch_lastAdds`, `fetch_empty_last`,
  `rejectedWordMemory_wellFormed`, `lastAddsMemory_wellFormed`.
* **A whole step, every outcome that retires.** `step_adds_clears_upper`,
  `step_cmp_writes_nothing`, `step_csinv_all_ones`: the facts `Step.addSub_w32_high`,
  `Step.addSub_zr_dest` and `Step.csinv_zr_else` on fixture words.
* **A whole step over B.cond and ORR.** `fetch_branch_1004`, `fetch_branch_1014`,
  `branchMemory_wellFormed`: the memory. `step_accepts_blt_taken`,
  `step_accepts_blt_not_taken`, `step_accepts_mov`: accepted outcomes.
  `step_rejects_blt_fallthrough`, `step_rejects_blt_target`, `step_rejects_unsupported_blt`,
  `step_rejects_mov_sp`: wrong outcomes. `step_blt_pc_only`, `step_mov_clears_upper`: the
  facts `Step.bCond_pc_only` and `Step.logicalShifted_w32_high` on fixture words.
* **A whole step over LDRB.** Accepted outcomes: `step_accepts_ldrb_offset`,
  `step_accepts_ldrb_pre`, `step_accepts_ldrb_post`, `step_accepts_ldrb_sp`,
  `step_accepts_ldrb_sp_post`, `step_accepts_ldrb_offset_sp_misaligned`,
  `step_accepts_ldrb_zr`, `step_accepts_ldrb_post_last_byte` (retired);
  `step_accepts_ldrb_sp_unmapped`, `step_accepts_ldrb_zr_not_readable`,
  `step_accepts_ldrb_zr_unmapped`, `step_accepts_ldrb_not_readable`,
  `step_accepts_ldrb_pre_unmapped` (`dataFault`); `step_accepts_ldrb_sp_misaligned`,
  `step_accepts_ldrb_sp_after_post`, `step_accepts_ldrb_sp_misaligned_unmapped` (the rule
  `spMisaligned`); `step_accepts_ldrb_overlap_unsupported` (`decodeRejects`). The only
  outcome: `step_ldrb_offset_only`, `step_ldrb_pre_only`, `step_ldrb_post_only`,
  `step_ldrb_sp_post_only`. Wrong outcomes: `step_ldrb_offset_rejects_sign_extended`,
  `step_ldrb_offset_rejects_upper_kept`, `step_ldrb_offset_rejects_pc_not_advanced`,
  `step_ldrb_pre_rejects_post_byte`, `step_ldrb_pre_rejects_no_writeback`,
  `step_ldrb_post_rejects_pre_byte`, `step_ldrb_post_rejects_no_writeback`,
  `step_ldrb_sp_rejects_dataFault`, `step_ldrb_sp_misaligned_rejects_retired`,
  `step_ldrb_sp_misaligned_rejects_dataFault`, `step_ldrb_sp_post_rejects_sp_kept`,
  `step_ldrb_sp_unmapped_rejects_unsupported`,
  `step_ldrb_sp_misaligned_unmapped_rejects_dataFault`,
  `step_ldrb_sp_misaligned_unmapped_rejects_retired`,
  `step_ldrb_offset_sp_misaligned_rejects_unsupported`, `step_ldrb_zr_rejects_unsupported`,
  `step_ldrb_zr_not_readable_rejects_retired`, `step_ldrb_zr_unmapped_rejects_retired`.
  `ldrb_sp_post_other_registers`: after the post-index load from the stack pointer, no
  register but the target differs. `step_ldrb_clears_upper`,
  `step_ldrb_keeps_memory_and_flags`: the facts `Step.ldrb_high` and `Step.ldrb_frame` on
  fixture words.
* **A whole step over CBZ, CBNZ, MOVZ and NOP.** Accepted outcomes:
  `step_accepts_cbz_taken`, `step_accepts_cbz_taken_upper`, `step_accepts_cbz_not_taken`,
  `step_accepts_cbnz_taken`, `step_accepts_cbnz_not_taken`,
  `step_accepts_cbnz_not_taken_upper`, `step_accepts_movz`, `step_accepts_nop`,
  `step_accepts_hint_unsupported`. Wrong outcomes: `step_cbz_taken_rejects_next_base`,
  `step_cbz_taken_upper_rejects_fallthrough`, `step_cbz_not_taken_rejects_target`,
  `step_cbnz_not_taken_rejects_target`, `step_nop_rejects_pc_not_advanced`.
  `step_cbz_pc_only`, `step_movz_clears_upper`: the facts `Step.compareBranch_pc_only` and
  `Step.moveWide_w32_high` on fixture words.
* **A whole step: more loads, every form with the stack pointer, the last instruction
  address.** Accepted outcomes: `step_accepts_ldrb_read_only`,
  `step_accepts_ldrb_from_code`, `step_accepts_ldrb_sp_low`, `step_accepts_ldrb_sp_pre`,
  `step_accepts_ldrb_sp_odd_offset` (retired); `step_accepts_ldrb_execute_only`
  (`dataFault`); `step_accepts_ldrb_sp_post_misaligned`,
  `step_accepts_ldrb_sp_pre_misaligned`, `step_accepts_ldrb_sp_odd_misaligned`,
  `step_accepts_ldrb_sp_last_address_misaligned` (the rule `spMisaligned`);
  `step_accepts_ldrb_last_address`, `step_accepts_ldrb_sp_last_address`,
  `step_accepts_cbz_last_address` (the rule `lastAddress`). Wrong outcomes:
  `step_ldrb_sp_pre_misaligned_rejects_retired`,
  `step_ldrb_sp_odd_offset_rejects_unsupported`,
  `step_ldrb_sp_odd_misaligned_rejects_retired`, `step_ldrb_execute_only_rejects_retired`,
  `step_ldrb_last_address_rejects_dataFault`, `step_cbz_last_address_rejects_retired`.
* **A whole step over BRK and ADD (immediate).** Accepted outcomes: `step_accepts_brk`
  (`trapped`), `step_accepts_brk_misaligned` (`fetchFails`), `step_accepts_add_x0_sp`,
  `step_accepts_add_sp_sp`, `step_accepts_add_sp_sp_misaligned`, `step_accepts_add_w`
  (retired); `step_accepts_brk_last_address` (the rule `lastAddress`);
  `step_accepts_brk_near_last` (`trapped`, one instruction before the last instruction
  address). Wrong outcomes: `step_brk_rejects_retired`, `step_brk_rejects_other_imm`,
  `step_brk_last_address_rejects_trapped`, `step_add_x0_sp_rejects_zr`,
  `step_add_w_rejects_64bit`. `step_add_sp_keeps_registers`: the fact
  `Step.addImm_sp_dest` on the word `910043ff`, in every state that fetches it.
* **A whole step over LDR.** Accepted outcomes: `step_accepts_ldr_x`,
  `step_accepts_ldr_w`, `step_accepts_ldr_w_unaligned`, `step_accepts_ldr_x_scaled`,
  `step_accepts_ldr_w_scaled`, `step_accepts_ldr_w_last`, `step_accepts_ldr_post_sp`,
  `step_accepts_ldr_post`, `step_accepts_ldr_post_sp_after_store`, `step_accepts_ldr_zr`,
  `step_accepts_ldr_zr_sp_misaligned`, `step_accepts_ldr_read_only`,
  `step_accepts_ldr_x_unaligned` (retired); `step_accepts_ldr_zr_not_readable`,
  `step_accepts_ldr_x_wraps` (`dataFault`); `step_accepts_ldr_post_sp_misaligned` (the rule
  `spMisaligned`). Wrong outcome: `step_ldr_zr_rejects_retired`. `step_ldr_x_keeps_memory`,
  `step_ldr_w_clears_upper`: the facts `Step.memory_unchanged` and `Step.ldr_w32_high` on
  the words `f9400001` and `b9400001`. `step_accepts_ret_execute_only`: a RET fetched from
  bytes that may be executed and not read.
* **A whole step over STR.** Accepted outcomes: `step_accepts_str_x`,
  `step_accepts_str_write_only`, `step_accepts_str_w`, `step_accepts_str_w_unaligned`,
  `step_accepts_str_zr`, `step_accepts_str_pre_sp`, `step_accepts_str_sp_scaled` (retired,
  each with the memory after the store); `step_accepts_str_read_only`,
  `step_accepts_str_execute_only`, `step_accepts_str_past_end`, `step_accepts_str_x_wraps`
  (`dataFault`); `step_accepts_str_pre_sp_misaligned`,
  `step_accepts_str_pre_sp_misaligned_unmapped` (the rule `spMisaligned`). Wrong outcomes:
  `step_str_read_only_rejects_retired`, `step_str_w_rejects_eight_bytes`,
  `step_str_pre_sp_misaligned_unmapped_rejects_dataFault`.

Not covered by an example: the shift ROR for an add or subtract, a 32-bit shift amount of
32 or more, a 32-bit MOVZ with `hw` of 2 or more, and an LDRB, LDR or STR with writeback
whose base register is its `Rt` and is not register 31. These are the kinds of instruction
that `decode` never gives (`decode_addSubShifted_wellFormed`,
`decode_logicalShifted_wellFormed`, `decode_moveWide_wellFormed`,
`decode_loadStoreImm_wellFormed`). Each of the four shifts of ORR has an example, ROR and
ASR at both data sizes.

## How the expected states are written

By hand. A state written out in this file uses a 64-bit write of a 64-bit literal, never
the model's 32-bit write. So such an example compares what a rule computes, through `X{}`
and `AddWithCarry`, with a value that does not go through the 32-bit write.

The expected state of a B.cond example is the state before with the PC set to a literal.
The addresses are worked out in the docstrings; the rule computes the target as the PC
plus `Spec.branchOffset`, a whole number times 4.

The expected state of an example of LDRB, CBZ, CBNZ, MOVZ, NOP, ADD (immediate), LDR or
STR is its start state with 64-bit writes of literals for the registers that change, a
write of the stack pointer where it changes, and the PC set to a literal. So "only these
change" is part of each statement. A 32-bit load is written as a 64-bit write of the
zero-extended value, never with the model's 32-bit write. The expected memory after an STR
is `Image.memory storeRegions ((address, bytes) :: storeImage)` with the bytes written out:
the regions of `storeMemory`, the stored bytes at `address`, and every other byte as
before. The expected outcome of a BRK is `trapped` with a literal.

The other expected states are the hand-written states `core1`, `core2` and `second1` to
`second4` of `Silmaril.Machine.AArch64.Step.Examples.Defs`. Of these, `core1`, `core2` and
`second2` are defined there with a 32-bit write of a 32-bit literal. So `adds_accepts`,
`csinv_else_accepts` and `csel_holds_accepts` do not test the clearing of bits 63:32 by
themselves. These do, each with a destination whose bits 63:32 are not zero before:
`adds_accepts_other_rd`, `adds_accepts_negative`, `add_w32_accepts`, `subs_accepts`,
`subs_accepts_rd`, `sub_w32_accepts`, `csel_else_accepts`, `csinv_holds_accepts`,
`csinv_else_accepts_rm` and `adds_rejects_upper_kept`. Each docstring gives the arithmetic.

## How they are proved

An accepting example is the rule itself, applied to the state; the kernel computes that the
rule's outcome is the expected one.

A rejecting example is proved from the rules read backwards (`ExecRel.ret_inv`,
`ExecRel.adds_inv` and the others of `Silmaril.Machine.AArch64.Rel.Thms`). Only the rules
for that instruction can have given the outcome, and each of them gives an outcome that
differs from the wrong one in one observation: the PC, a register, the stack pointer or
the flags. For a select, a conditional branch or a compare and branch, the rule of the
branch that is not taken is excluded by its premise. For a load, the byte at the address is
a fact about the memory, which excludes the rule for the failed load, or the rule for the
load that succeeds (`ldrb_offset_only`, `ldrb_pre_only`, `ldrb_post_only`,
`ldr_offset_only`). For a store, the memory in a retired outcome is the one `store` gives
(`ExecRel.str_memory`, `Step.str_memory`), and on an image-backed memory that is the image
with the stored bytes in front (`Image.store_memory_eq_some_iff`). Two memories are not
compared by `decide`, so a wrong memory is refused through an observation of it: a load
from the right memory and from the wrong one give different values, and each is a fact
proved by the recipe.

For a whole step, an accepting example is a rule of `Step` applied to facts that the kernel
has checked: a fact about the example memory (`fetch_1000` and the others of
`Silmaril.Machine.AArch64.Step.Examples.Thms`, or a failed fetch by
`fetch_eq_none_of_misaligned` or `fetch_eq_none_of_not_executable`), and a fact about
`decode` (`Silmaril.Machine.AArch64.Decode.Thms`). The rule `executes` takes five
arguments. The fourth is what `ExecRel` allows for the instruction: for the examples on
`memory` and `branchMemory` it is the accepting example for the instruction
(`adds_accepts`, `csinv_else_accepts`, `ret_accepts`, `blt_taken_accepts` and the others),
and for the examples on `loadMemory` and the memories after it the rule of `ExecRel` is
applied in place. The fifth is the premise about the stack pointer: `nofun` for an
instruction that is not a load or a store through register 31, and a fact about SP for one
that is. A rejecting example is proved from the rules of `Step` read backwards
(`Step.eq_fetchFault_of_fetch_none` and the others of `Silmaril.Machine.AArch64.Rel.Thms`):
the outcome of the one rule that fits the state differs from the wrong one. Some examples
apply a general fact to a word: `step_adds_clears_upper`, `step_cmp_writes_nothing`,
`step_csinv_all_ones`, `step_blt_pc_only`, `step_mov_clears_upper`,
`step_ldrb_clears_upper`, `step_ldrb_keeps_memory_and_flags`, `step_cbz_pc_only`,
`step_movz_clears_upper`, `step_add_sp_keeps_registers`, `step_ldr_x_keeps_memory` and
`step_ldr_w_clears_upper`. They hold for every outcome that retires, so they need no
expected state; the last three are stated for every state that fetches the word.

## What a rejecting example says

Each wrong outcome stands for one mistake a model could make, named in its docstring. A
rejecting example excludes the outcomes in its statement and no others: one outcome, or,
where the statement is for every `word` or every `next` (as in
`step_rejects_unsupported_misaligned` and `step_rejects_retired_last_address`), every
outcome of one kind. `step_adds_only` excludes every outcome but the right one. That the
rules allow exactly one outcome is `ExecRel.unique` and `ExecRel.of_exec` of
`Silmaril.Machine.AArch64.Rel.Thms`, and for a whole step `Step.unique` and `Step.of_step`.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64.Rel.Examples

open Silmaril.Machine.AArch64.Step.Examples

/-! ## RET -/

/-- `RET` with X30 = `0x4000`: the PC becomes `0x4000`. Nothing else changes. -/
theorem ret_accepts :
    ExecRel (.ret 30) ⟨core2, memory⟩ (.retired ⟨core2.setPC 0x4000#64, memory⟩) :=
  .ret ⟨core2, memory⟩ 30

/-- `RET` with X30 = `0x00000001_00004000`, an address above `2^32`: the PC gets all 64
bits of the register, not only the low 32. -/
theorem ret_accepts_far :
    ExecRel (.ret 30) ⟨core2.writeX .w64 30 0x0000000100004000#64, memory⟩
      (.retired ⟨(core2.writeX .w64 30 0x0000000100004000#64).setPC 0x0000000100004000#64,
        memory⟩) :=
  .ret ⟨core2.writeX .w64 30 0x0000000100004000#64, memory⟩ 30

/-- `RET` with register 31, in any state: register 31 is the zero register here, not the
stack pointer, so the PC becomes 0 whatever SP holds. -/
theorem ret_accepts_zr (m : MState) :
    ExecRel (.ret 31) m (.retired ⟨m.core.setPC 0#64, m.memory⟩) :=
  .ret m 31

/-- The mistake: RET treated as an instruction that does not branch. The RET is at
`0x1008`, and `0x1008 + 4` is `0x100C`. The rule gives PC = X30 = `0x4000`, so the outcome
with PC = `0x100C` is not allowed. -/
theorem ret_rejects_pc_plus_four :
    ¬ ExecRel (.ret 30) ⟨core2, memory⟩ (.retired ⟨core2.setPC 0x100C#64, memory⟩) :=
  fun h => absurd (congrArg (·.core.pc) (Outcome.retired.inj h.ret_inv)) (by decide)

/-- The mistake: a rule that faults. No rule gives `fetchFault`: every rule ends in
`retired`, or, for a load or a store whose access fails, in `dataFault`, or, for a BRK, in
`trapped`. So in no state does RET end with `fetchFault`. -/
theorem ret_rejects_fetchFault (m : MState) : ¬ ExecRel (.ret 30) m .fetchFault :=
  fun h => Outcome.noConfusion h.ret_inv

/-! ## ADDS -/

/-- `ADDS W0, W0, W1` with W0 = `0xFFFFFFFF` and W1 = 1. The whole-number sum is
`0x1_00000000`, which is `2^32`. Its low 32 bits are 0, so W0 = 0, Z = 1 and N = 0. The
result 0 is not the sum `2^32`, so C = 1. As signed numbers the sum is `-1 + 1 = 0`, and
the result read as a signed number is 0 too, so V = 0. The 32-bit write clears bits 63:32
of X0, which held `0xDEADBEEF`. The PC moves from `0x1000` to `0x1004`. -/
theorem adds_accepts :
    ExecRel (.addSubShifted .w32 .add true 0 0 1 .lsl 0) ⟨core0, memory⟩
      (.retired ⟨core1, memory⟩) :=
  .adds ⟨core0, memory⟩ .w32 0 0 1 .lsl 0

/-- `ADDS W3, W0, W2` with W0 = `0xFFFFFFFF`, W2 = 5 and X3 = `0xAAAAAAAA_55555555` before:
three different registers, a result that is not zero, and a destination whose old value is
not zero in either half. The whole-number sum is `0x1_00000004`. Its low 32 bits are the
result 4: not negative, so N = 0, and not zero, so Z = 0. The result 4 is not the sum, so
C = 1. As signed numbers the sum is `-1 + 5 = 4`, the same as the result, so V = 0. X3
becomes `0x00000000_00000004`: nothing of its old value is left. X0 and X2 are only read.
The PC moves from `0x5000` to `0x5004`. -/
theorem adds_accepts_other_rd :
    ExecRel (.addSubShifted .w32 .add true 3 0 2 .lsl 0)
      ⟨second0.writeX .w64 3 0xAAAAAAAA55555555#64, memory⟩
      (.retired ⟨(((second0.writeX .w64 3 0xAAAAAAAA55555555#64).writeX .w64 3 0x4#64).setNZCV
        ⟨false, false, true, false⟩).setPC 0x5004#64, memory⟩) :=
  .adds ⟨second0.writeX .w64 3 0xAAAAAAAA55555555#64, memory⟩ .w32 3 0 2 .lsl 0

/-- `ADDS W0, W0, W0` with W0 = `0xFFFFFFFF`: the whole-number sum is `0x1_FFFFFFFE`. Its
low 32 bits are the result `0xFFFFFFFE`, which is `-2` as a signed number: N = 1, Z = 0.
The result is not the sum, so C = 1. As signed numbers the sum is `-1 + -1 = -2`, the same
as the result, so V = 0. Bit 31 of the result is set, and X0 is still
`0x00000000_FFFFFFFE`: the 32-bit write extends with zeros, not with the sign bit. -/
theorem adds_accepts_negative :
    ExecRel (.addSubShifted .w32 .add true 0 0 0 .lsl 0) ⟨core0, memory⟩
      (.retired ⟨((core0.writeX .w64 0 0xFFFFFFFE#64).setNZCV ⟨true, false, true, false⟩).setPC
        0x1004#64, memory⟩) :=
  .adds ⟨core0, memory⟩ .w32 0 0 0 .lsl 0

/-- `ADDS W2, W0, W1` with W0 = `0x7FFFFFFF`, the largest positive 32-bit signed number, and
W1 = 1, all else zero. The whole-number sum is `0x80000000`, which fits in 32 bits, so the
result is the sum and C = 0. The result is `-2^31` as a signed number: N = 1, Z = 0. As
signed numbers the sum is `2^31`, which is not the result, so V = 1: signed overflow. The
PC moves from 0 to 4. -/
theorem adds_accepts_overflow :
    ExecRel (.addSubShifted .w32 .add true 2 0 1 .lsl 0)
      ⟨(zero.writeX .w64 0 0x7FFFFFFF#64).writeX .w64 1 0x1#64, memory⟩
      (.retired ⟨((((zero.writeX .w64 0 0x7FFFFFFF#64).writeX .w64 1 0x1#64).writeX .w64 2
        0x80000000#64).setNZCV ⟨true, false, false, true⟩).setPC 0x4#64, memory⟩) :=
  .adds ⟨(zero.writeX .w64 0 0x7FFFFFFF#64).writeX .w64 1 0x1#64, memory⟩ .w32 2 0 1 .lsl 0

/-- `ADDS W3, W1, W0, LSR #4` with W1 = 1 and W0 = `0xFFFFFFFF`, the low half of X0 =
`0xDEADBEEF_FFFFFFFF`. The shift is on the 32-bit value: `0xFFFFFFFF` shifted right by 4 is
`0x0FFFFFFF`, with zeros coming in at the top and nothing of X0's upper half. Adding 1
gives `0x10000000`: N = 0, Z = 0, and the sum fits, so C = 0 and V = 0. -/
theorem adds_lsr_accepts :
    ExecRel (.addSubShifted .w32 .add true 3 1 0 .lsr 4) ⟨core0, memory⟩
      (.retired ⟨((core0.writeX .w64 3 0x10000000#64).setNZCV
        ⟨false, false, false, false⟩).setPC 0x1004#64, memory⟩) :=
  .adds ⟨core0, memory⟩ .w32 3 1 0 .lsr 4

/-- The mistake: a 32-bit write that keeps bits 63:32. X0 was `0xDEADBEEF_FFFFFFFF`; with
the upper half kept and the low half 0 it would be `0xDEADBEEF_00000000`. The rule gives
X0 = 0, so that outcome is not allowed. The flags and the PC of the wrong outcome are the
right ones; only X0 differs. -/
theorem adds_rejects_upper_kept :
    ¬ ExecRel (.addSubShifted .w32 .add true 0 0 1 .lsl 0) ⟨core0, memory⟩
      (.retired ⟨((core0.writeX .w64 0 0xDEADBEEF00000000#64).setNZCV
        ⟨false, true, true, false⟩).setPC 0x1004#64, memory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.adds_inv)) (by decide)

/-- The mistake: the PC not advanced. The wrong outcome is `core1`, the right registers and
flags, with the PC still at `0x1000`. The rule gives PC = `0x1000 + 4` = `0x1004`. -/
theorem adds_rejects_pc_not_advanced :
    ¬ ExecRel (.addSubShifted .w32 .add true 0 0 1 .lsl 0) ⟨core0, memory⟩
      (.retired ⟨core1.setPC 0x1000#64, memory⟩) :=
  fun h => absurd (congrArg (·.core.pc) (Outcome.retired.inj h.adds_inv)) (by decide)

/-! ## SUBS and SUB -/

/-- `CMP W0, W1`, that is `SUBS WZR, W0, W1`, with W0 = `0xFFFFFFFF` and W1 = 1. The rule
adds W0, NOT W1 = `0xFFFFFFFE` and the carry-in 1: the whole-number sum is `0x1_FFFFFFFE`.
Its low 32 bits are the result `0xFFFFFFFE`, which is `-2` as a signed number: negative,
so N = 1, and not zero, so Z = 0. The result is not the sum, so C = 1. As signed numbers
the sum is `-1 + -2 + 1 = -2`, the same as the result, so V = 0. The destination is
register 31, the zero register, so no register changes. The PC moves from `0x5000` to
`0x5004`. -/
theorem cmp_accepts :
    ExecRel (.addSubShifted .w32 .sub true 31 0 1 .lsl 0) ⟨second0, memory⟩
      (.retired ⟨second1, memory⟩) :=
  .subs ⟨second0, memory⟩ .w32 31 0 1 .lsl 0

/-- `SUBS W3, W1, W2` with W1 = 1, W2 = 5 and X3 = `0xAAAAAAAA_55555555` before: a SUBS
that writes a register. The rule adds W1, NOT W2 = `0xFFFFFFFA` and the carry-in 1: the
whole-number sum is `0xFFFFFFFC`, which fits in 32 bits. So the result is `0xFFFFFFFC`,
which is `-4` as a signed number (`1 - 5`): N = 1, Z = 0. The result is the sum, so C = 0:
this subtraction borrows. As signed numbers the sum is `1 + -6 + 1 = -4`, the same as the
result, so V = 0. X3 becomes `0x00000000_FFFFFFFC`. Compare `cmp_accepts`, where there is
no borrow and C = 1. -/
theorem subs_accepts :
    ExecRel (.addSubShifted .w32 .sub true 3 1 2 .lsl 0)
      ⟨second0.writeX .w64 3 0xAAAAAAAA55555555#64, memory⟩
      (.retired ⟨(((second0.writeX .w64 3 0xAAAAAAAA55555555#64).writeX .w64 3
        0x00000000FFFFFFFC#64).setNZCV ⟨true, false, false, false⟩).setPC 0x5004#64, memory⟩) :=
  .subs ⟨second0.writeX .w64 3 0xAAAAAAAA55555555#64, memory⟩ .w32 3 1 2 .lsl 0

/-- The mistake: C as a borrow flag, the x86 convention. `0xFFFFFFFF - 1` does not borrow,
so a borrow flag would be 0. The wrong outcome has N=1 Z=0 C=0 V=0. The rule gives C = 1,
so that outcome is not allowed. -/
theorem cmp_rejects_borrow_carry :
    ¬ ExecRel (.addSubShifted .w32 .sub true 31 0 1 .lsl 0) ⟨second0, memory⟩
      (.retired ⟨(second0.setNZCV ⟨true, false, false, false⟩).setPC 0x5004#64, memory⟩) :=
  fun h => absurd (congrArg (·.core.nzcv) (Outcome.retired.inj h.subs_inv)) (by decide)

/-- `SUB X0, X1, X0` with X1 = 1 and X0 = `0x00000000_FFFFFFFF`, at 64 bits. The rule adds
X1, NOT X0 = `0xFFFFFFFF_00000000` and the carry-in 1: `0xFFFFFFFF_00000002`. This is
`1 - 0xFFFFFFFF` modulo `2^64`. The flags stay. The PC moves from `0x5008` to `0x500C`. -/
theorem sub_accepts :
    ExecRel (.addSubShifted .w64 .sub false 0 1 0 .lsl 0) ⟨second2, memory⟩
      (.retired ⟨second3, memory⟩) :=
  .sub ⟨second2, memory⟩ .w64 0 1 0 .lsl 0

/-- `SUBS W0, W0, W1` with W0 = `0xFFFFFFFF` and W1 = 1: the same subtraction as in
`cmp_accepts`, with the same flags N=1 Z=0 C=1 V=0, but the result `0xFFFFFFFE` is written
to W0. X0 held `0xDEADBEEF_FFFFFFFF` and becomes `0x00000000_FFFFFFFE`. -/
theorem subs_accepts_rd :
    ExecRel (.addSubShifted .w32 .sub true 0 0 1 .lsl 0) ⟨second0, memory⟩
      (.retired ⟨((second0.writeX .w64 0 0xFFFFFFFE#64).setNZCV
        ⟨true, false, true, false⟩).setPC 0x5004#64, memory⟩) :=
  .subs ⟨second0, memory⟩ .w32 0 0 1 .lsl 0

/-- `SUBS W3, W0, W0, LSR #1` with W0 = `0xFFFFFFFF`: the second operand is `0xFFFFFFFF`
shifted right by 1, `0x7FFFFFFF`. The rule adds W0, NOT of it = `0x80000000` and the
carry-in 1: the whole-number sum is `0x1_80000000`. The result `0x80000000` is `-2^31` as a
signed number: N = 1, Z = 0. The result is not the sum, so C = 1 (no borrow). As signed
numbers the sum is `-1 + -2^31 + 1 = -2^31`, the same as the result, so V = 0. -/
theorem subs_lsr_accepts :
    ExecRel (.addSubShifted .w32 .sub true 3 0 0 .lsr 1) ⟨second0, memory⟩
      (.retired ⟨((second0.writeX .w64 3 0x80000000#64).setNZCV
        ⟨true, false, true, false⟩).setPC 0x5004#64, memory⟩) :=
  .subs ⟨second0, memory⟩ .w32 3 0 0 .lsr 1

/-- `SUB W0, W0, W1` with W0 = `0xFFFFFFFF` and W1 = 1, at 32 bits: W0 = `0xFFFFFFFE`. The
32-bit write clears bits 63:32 of X0, which held `0xDEADBEEF`. The flags stay all zero,
although the same subtraction as SUBS would set N and C. -/
theorem sub_w32_accepts :
    ExecRel (.addSubShifted .w32 .sub false 0 0 1 .lsl 0) ⟨second0, memory⟩
      (.retired ⟨(second0.writeX .w64 0 0xFFFFFFFE#64).setPC 0x5004#64, memory⟩) :=
  .sub ⟨second0, memory⟩ .w32 0 0 1 .lsl 0

/-- `SUB X3, X1, X0, ASR #4` with X1 = 1 and X0 = `0xFFFFFFFF_00000002`. The second operand
is X0 shifted right arithmetically by 4, `0xFFFFFFFF_F0000000`. NOT of it is
`0x00000000_0FFFFFFF`, and `1 + 0x0FFFFFFF + 1` is `0x10000001`. -/
theorem sub_asr_accepts :
    ExecRel (.addSubShifted .w64 .sub false 3 1 0 .asr 4) ⟨second3, memory⟩
      (.retired ⟨(second3.writeX .w64 3 0x10000001#64).setPC 0x5010#64, memory⟩) :=
  .sub ⟨second3, memory⟩ .w64 3 1 0 .asr 4

/-! ## ADD -/

/-- `ADD X0, X1, X2, LSL #3` with X1 = 1 and X2 = 5: `5` shifted left by 3 is `40`, and
`1 + 40 = 41 = 0x29`. The PC moves from `0x500C` to `0x5010`. -/
theorem add_lsl_accepts :
    ExecRel (.addSubShifted .w64 .add false 0 1 2 .lsl 3) ⟨second3, memory⟩
      (.retired ⟨second4, memory⟩) :=
  .add ⟨second3, memory⟩ .w64 0 1 2 .lsl 3

/-- `ADD X3, X1, X0, LSR #4` with X1 = 1 and X0 = `0xFFFFFFFF_00000002`. A logical shift
right by 4 moves every hex digit one place down, drops the lowest digit `2` and puts a zero
digit at the top: `0x0FFFFFFF_F0000000`. Adding 1 gives X3 = `0x0FFFFFFF_F0000001`. The PC
moves from `0x500C` to `0x5010`. -/
theorem add_lsr_accepts :
    ExecRel (.addSubShifted .w64 .add false 3 1 0 .lsr 4) ⟨second3, memory⟩
      (.retired ⟨(second3.writeX .w64 3 0x0FFFFFFFF0000001#64).setPC 0x5010#64, memory⟩) :=
  .add ⟨second3, memory⟩ .w64 3 1 0 .lsr 4

/-- `ADD X3, X1, X0, ASR #4` with the same values. An arithmetic shift right copies the
sign bit in at the top. Bit 63 of X0 is 1, so the top digit becomes `F`:
`0xFFFFFFFF_F0000000`. Adding 1 gives X3 = `0xFFFFFFFF_F0000001`. Compare
`add_lsr_accepts`: the two shifts differ in the top four bits only. -/
theorem add_asr_accepts :
    ExecRel (.addSubShifted .w64 .add false 3 1 0 .asr 4) ⟨second3, memory⟩
      (.retired ⟨(second3.writeX .w64 3 0xFFFFFFFFF0000001#64).setPC 0x5010#64, memory⟩) :=
  .add ⟨second3, memory⟩ .w64 3 1 0 .asr 4

/-- `ADD W0, W0, W1` with W0 = `0xFFFFFFFF` and W1 = 1, at 32 bits: W0 = 0, and the write
clears bits 63:32 of X0, which held `0xDEADBEEF`. The flags stay all zero: ADD does not
write them, although the same addition as ADDS sets Z and C (`adds_accepts`). -/
theorem add_w32_accepts :
    ExecRel (.addSubShifted .w32 .add false 0 0 1 .lsl 0) ⟨core0, memory⟩
      (.retired ⟨(core0.writeX .w64 0 0x0#64).setPC 0x1004#64, memory⟩) :=
  .add ⟨core0, memory⟩ .w32 0 0 1 .lsl 0

/-- `ADD X3, XZR, X1` with X1 = 1 and SP = `0x8000`: register 31 as the first operand is
the zero register, so X3 = `0 + 1` = 1, not `0x8001`. -/
theorem add_zr_accepts :
    ExecRel (.addSubShifted .w64 .add false 3 31 1 .lsl 0)
      ⟨second3.writeSP .w64 0x8000#64, memory⟩
      (.retired ⟨((second3.writeSP .w64 0x8000#64).writeX .w64 3 0x1#64).setPC 0x5010#64,
        memory⟩) :=
  .add ⟨second3.writeSP .w64 0x8000#64, memory⟩ .w64 3 31 1 .lsl 0

/-! ## CSEL

The state `second1` has X0 = `0xDEADBEEF_FFFFFFFF`, X1 = 1, X2 = 5, the flags N=1 Z=0 C=1
V=0 and the PC at `0x5004`. -/

/-- `CSEL W0, W0, W2, LE`. LE (`1101`) is `!(Z == 0 && N == V)`. Here N = 1 and V = 0, so
N and V differ and LE holds. W0 is written with W0 = `0xFFFFFFFF`, not with W2 = 5. The
32-bit write clears bits 63:32 of X0, which held `0xDEADBEEF`. The PC moves to `0x5008`. -/
theorem csel_holds_accepts :
    ExecRel (.condSelect .w32 .csel 0 0 2 0b1101#4) ⟨second1, memory⟩
      (.retired ⟨second2, memory⟩) :=
  .cselHolds .w32 0 0 2 (by decide)

/-- `CSEL W0, W0, W2, GT`. GT (`1100`) is `Z == 0 && N == V`. Here N = 1 and V = 0, so GT
does not hold. W0 is written with W2 = 5, and X0 becomes `0x00000000_00000005`. -/
theorem csel_else_accepts :
    ExecRel (.condSelect .w32 .csel 0 0 2 0b1100#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0x5#64).setPC 0x5008#64, memory⟩) :=
  .cselElse .w32 0 0 2 (by decide)

/-- The mistake: the else branch although the condition holds. LE holds in `second1`, so
the rule for the else branch does not apply, and the rule that applies gives X0 =
`0xFFFFFFFF`. The outcome with X0 = 5 is not allowed. -/
theorem csel_rejects_wrong_branch :
    ¬ ExecRel (.condSelect .w32 .csel 0 0 2 0b1101#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0x5#64).setPC 0x5008#64, memory⟩) :=
  fun h => h.csel_inv.elim
    (fun e => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- `CSEL W0, W1, W2, EQ` in `second1`. EQ (`0000`) is `Z == 1`. Here Z = 0, so EQ does
not hold and W0 is written with W2 = 5. -/
theorem csel_else_accepts_eq :
    ExecRel (.condSelect .w32 .csel 0 1 2 0b0000#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0x5#64).setPC 0x5008#64, memory⟩) :=
  .cselElse .w32 0 1 2 (by decide)

/-- `CSEL W0, W1, W2, NV` in `second1`. The condition `1111` always holds: NV "exists only
to provide a valid disassembly of the 0b1111 encoding, otherwise its behavior is identical
to AL" (Arm ARM C1.2.4, Table C1-1, note b, p. C1-350). So W0 is written with W1 = 1. -/
theorem csel_holds_accepts_nv :
    ExecRel (.condSelect .w32 .csel 0 1 2 0b1111#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0x1#64).setPC 0x5008#64, memory⟩) :=
  .cselHolds .w32 0 1 2 (by decide)

/-- The mistake: the then branch although the condition does not hold. GT does not hold in
`second1`, so the rule for the then branch does not apply, and the rule that applies gives
X0 = 5. The outcome `second2`, with W0 kept, is not allowed. -/
theorem csel_rejects_holds_branch :
    ¬ ExecRel (.condSelect .w32 .csel 0 0 2 0b1100#4) ⟨second1, memory⟩
      (.retired ⟨second2, memory⟩) :=
  fun h => h.csel_inv.elim (fun e => absurd e.1 (by decide))
    (fun e => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj e.2)) (by decide))

/-! ## CSINV -/

/-- `CSINV W0, W1, W2, LE` in `second1`. LE holds (N = 1, V = 0), so W0 is written with
W1 = 1, and nothing is inverted. X0 becomes `0x00000000_00000001`. -/
theorem csinv_holds_accepts :
    ExecRel (.condSelect .w32 .csinv 0 1 2 0b1101#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0x1#64).setPC 0x5008#64, memory⟩) :=
  .csinvHolds .w32 0 1 2 (by decide)

/-- `CSINV W0, W0, WZR, CC` in `core1`, where C = 1. CC (`0011`) is `C == 0`, so it does
not hold. W0 is written with NOT WZR: WZR reads as 0, and NOT of 0 at 32 bits is
`0xFFFFFFFF`. The PC moves from `0x1004` to `0x1008`. -/
theorem csinv_else_accepts :
    ExecRel (.condSelect .w32 .csinv 0 0 31 0b0011#4) ⟨core1, memory⟩
      (.retired ⟨core2, memory⟩) :=
  .csinvElse .w32 0 0 31 (by decide)

/-- `CSINV W0, W1, W2, GT` in `second1`. GT does not hold (N = 1, V = 0), so W0 is written
with NOT W2. W2 = 5 = `0x00000005`, and NOT of it at 32 bits is `0xFFFFFFFA`. The inversion
is at 32 bits and the write then clears bits 63:32, so X0 is `0x00000000_FFFFFFFA`, not
`0xFFFFFFFF_FFFFFFFA`. -/
theorem csinv_else_accepts_rm :
    ExecRel (.condSelect .w32 .csinv 0 1 2 0b1100#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0xFFFFFFFA#64).setPC 0x5008#64, memory⟩) :=
  .csinvElse .w32 0 1 2 (by decide)

/-- `CSINV W0, W1, W2, EQ` in `second1`. EQ does not hold (Z = 0), so W0 is written with
NOT W2 = `0xFFFFFFFA`. -/
theorem csinv_else_accepts_eq :
    ExecRel (.condSelect .w32 .csinv 0 1 2 0b0000#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0xFFFFFFFA#64).setPC 0x5008#64, memory⟩) :=
  .csinvElse .w32 0 1 2 (by decide)

/-- `CSINV W0, W1, W2, NV` in `second1`. The condition `1111` always holds
(`csel_holds_accepts_nv`), so W0 is written with W1 = 1. -/
theorem csinv_holds_accepts_nv :
    ExecRel (.condSelect .w32 .csinv 0 1 2 0b1111#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0x1#64).setPC 0x5008#64, memory⟩) :=
  .csinvHolds .w32 0 1 2 (by decide)

/-- `CSINV W0, W0, WZR, CC` in `core1` with SP = `0x8000`: register 31 as the second
operand is the zero register, so W0 = NOT 0 = `0xFFFFFFFF`, not NOT of the stack pointer,
which would be `0xFFFF7FFF`. -/
theorem csinv_zr_accepts_sp :
    ExecRel (.condSelect .w32 .csinv 0 0 31 0b0011#4) ⟨core1.writeSP .w64 0x8000#64, memory⟩
      (.retired ⟨((core1.writeSP .w64 0x8000#64).writeX .w64 0 0xFFFFFFFF#64).setPC
        0x1008#64, memory⟩) :=
  .csinvElse .w32 0 0 31 (by decide)

/-- The mistake: the else branch although the condition holds. LE holds in `second1`, so
the rule that applies gives X0 = W1 = 1. The outcome with X0 = NOT W2 = `0xFFFFFFFA` is not
allowed. -/
theorem csinv_rejects_else_branch :
    ¬ ExecRel (.condSelect .w32 .csinv 0 1 2 0b1101#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0xFFFFFFFA#64).setPC 0x5008#64, memory⟩) :=
  fun h => h.csinv_inv.elim
    (fun e => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- The mistake: `NOT` left out, with three different registers. GT does not hold in
`second1`, so the rule that applies gives W0 = NOT W2 = `0xFFFFFFFA`. Without the `NOT`, W0
would be W2 = 5. That outcome is not allowed; it is also not what taking W1 = 1 would
give. -/
theorem csinv_rejects_not_left_out_rm :
    ¬ ExecRel (.condSelect .w32 .csinv 0 1 2 0b1100#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0x5#64).setPC 0x5008#64, memory⟩) :=
  fun h => h.csinv_inv.elim (fun e => absurd e.1 (by decide))
    (fun e => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj e.2)) (by decide))

/-- The mistake: `NOT` left out, CSINV treated as CSEL. CC does not hold in `core1`, so
the rule that applies gives W0 = NOT WZR = `0xFFFFFFFF`. Without the `NOT`, W0 would be
WZR = 0. The outcome with X0 = 0 is not allowed. In `core1` W0 is 0 as well, so this
outcome is also what taking W0 would give; `csinv_rejects_not_left_out_rm` separates the
two. -/
theorem csinv_rejects_not_left_out :
    ¬ ExecRel (.condSelect .w32 .csinv 0 0 31 0b0011#4) ⟨core1, memory⟩
      (.retired ⟨(core1.writeX .w64 0 0x0#64).setPC 0x1008#64, memory⟩) :=
  fun h => h.csinv_inv.elim (fun e => absurd e.1 (by decide))
    (fun e => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj e.2)) (by decide))

/-! ## B.cond

The state `branch0 flags` has X0 = `0xDEADBEEF_FFFFFFFF`, X1 = 1, X30 = `0x4000`, SP =
`0x8000`, the flags `flags` and the PC at `0x1004`. The instruction `.bCond 0b1011#4 4#19`
is `B.LT` with `imm19 = 4`, the word `5400008b`: its offset is `4 * 4 = 16`, so its target
from `0x1004` is `0x1014`. -/

/-- `B.LT` with N = 1 and V = 0. LT (`1011`) is `N != V`, so it holds and the branch is
taken: the PC moves from `0x1004` to `0x1004 + 16 = 0x1014`. Nothing else changes. -/
theorem blt_taken_accepts :
    ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨true, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x1014#64, branchMemory⟩) :=
  .bCondTaken 4#19 (by decide)

/-- `B.LT` with N = 0, Z = 0, C = 1 and V = 1: N and V differ the other way round, and LT
holds as well. These are the flags of a compare whose subtraction overflows, such as
`-2^31` with 1: `0x80000000 + 0xFFFFFFFE + 1` is `0x1_7FFFFFFF`, so the result
`0x7FFFFFFF` is positive, with a carry out, and it is not the signed difference
`-2^31 - 1`. Still the first number is the smaller one. The PC moves to `0x1014`. -/
theorem blt_taken_accepts_v :
    ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨false, false, true, true⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, false, true, true⟩).setPC 0x1014#64, branchMemory⟩) :=
  .bCondTaken 4#19 (by decide)

/-- `B.LT` with N = 0 and V = 0: N and V are equal, so LT does not hold and the branch is
not taken. The PC moves from `0x1004` to `0x1008`, the next instruction. -/
theorem blt_not_taken_accepts :
    ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨false, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, false, false, false⟩).setPC 0x1008#64, branchMemory⟩) :=
  .bCondNotTaken 4#19 (by decide)

/-- `B.LT` with N = 1 and V = 1: N and V are equal again, so LT does not hold, although N
is set. LT is `N != V`, not `N == 1`. The PC moves to `0x1008`. -/
theorem blt_not_taken_accepts_nv :
    ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨true, false, false, true⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, true⟩).setPC 0x1008#64, branchMemory⟩) :=
  .bCondNotTaken 4#19 (by decide)

/-- The mistake: a branch that is never taken. LT holds with N = 1 and V = 0, so the rule
for the branch that is not taken does not apply, and the rule that applies gives PC =
`0x1014`. The outcome with PC = `0x1008` is not allowed. -/
theorem blt_taken_rejects_fallthrough :
    ¬ ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨true, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x1008#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- The mistake: the offset added to the address of the next instruction. The branch is at
`0x1004` and the next instruction at `0x1008`; `0x1008 + 16` is `0x1018`. The rule adds the
offset to the address of the branch itself and gives `0x1014`. -/
theorem blt_taken_rejects_next_base :
    ¬ ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨true, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x1018#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- `B.LT` with N = 1 and V = 0 at `0x00000001_00001004`, an address above `2^32`. The
branch is taken, and the target is `0x00000001_00001004 + 16 = 0x00000001_00001014`: the
addition is on all 64 bits of the PC. -/
theorem blt_taken_accepts_far :
    ExecRel (.bCond 0b1011#4 4#19)
      ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x0000000100001004#64, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x0000000100001014#64,
        branchMemory⟩) :=
  .bCondTaken 4#19 (by decide)

/-- The mistake: the target cut to 32 bits. The low half of `0x00000001_00001014` is
`0x1014`, with bit 32 of the PC lost. The rule gives `0x00000001_00001014`. -/
theorem blt_taken_rejects_truncated :
    ¬ ExecRel (.bCond 0b1011#4 4#19)
      ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x0000000100001004#64, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x1014#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- The mistake: a branch that is always taken. LT does not hold with N = 0 and V = 0, so
the rule for the taken branch does not apply, and the rule that applies gives PC =
`0x1008`. The outcome with PC = `0x1014` is not allowed. -/
theorem blt_not_taken_rejects_target :
    ¬ ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨false, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, false, false, false⟩).setPC 0x1014#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim (fun e => absurd e.1 (by decide))
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))

/-- `B.EQ` with `imm19 = 0x7FFFF`, the word `54ffffe0`, at `0x1008` with N = 0, Z = 1, C = 1
and V = 0, the flags of a compare of two equal numbers. EQ (`0000`) is `Z == 1`, so the
branch is taken. `0x7FFFF` is `-1` as a signed 19-bit number, so the
offset is `-4` and the PC moves back from `0x1008` to `0x1004`. -/
theorem beq_backward_accepts :
    ExecRel (.bCond 0b0000#4 0x7FFFF#19)
      ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1008#64, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1004#64, branchMemory⟩) :=
  .bCondTaken 0x7FFFF#19 (by decide)

/-- The mistake: the offset extended with zeros, not with the sign bit. `imm19` with two
zero bits appended is `0x1FFFFC`; taken as a positive number it gives the target
`0x1008 + 0x1FFFFC = 0x201004`. The rule gives `0x1004`. -/
theorem beq_backward_rejects_zero_extended :
    ¬ ExecRel (.bCond 0b0000#4 0x7FFFF#19)
      ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1008#64, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x201004#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- The mistake: `imm19` taken as a number of bytes, not multiplied by 4. The target would
be `0x1008 - 1 = 0x1007`. The rule gives `0x1008 - 4 = 0x1004`. -/
theorem beq_backward_rejects_not_scaled :
    ¬ ExecRel (.bCond 0b0000#4 0x7FFFF#19)
      ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1008#64, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1007#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- `B.LE` with `imm19 = 0x7FFEE`, the word `54fffdcd`, with N = 0, Z = 1, C = 1 and V = 0:
the flags of a compare of two equal numbers (`x + NOT x + 1` is `2^32`: the result is 0,
with a carry out). LE (`1101`) is `!(Z == 0 && N == V)`; Z is 1, so LE holds and the branch
is taken. `0x7FFEE` is `-18` as a signed 19-bit number, so the
offset is `-72 = -0x48` and the PC moves from `0x1004` to `0x1004 - 0x48 = 0xFBC`. -/
theorem ble_taken_accepts_z :
    ExecRel (.bCond 0b1101#4 0x7FFEE#19) ⟨branch0 ⟨false, true, true, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, true, true, false⟩).setPC 0xFBC#64, branchMemory⟩) :=
  .bCondTaken 0x7FFEE#19 (by decide)

/-- `B.LT` on the same flags, N = 0, Z = 1, C = 1 and V = 0: N and V are equal, so LT does
not hold and the branch is not taken. With `ble_taken_accepts_z` this tells LE from LT:
after a compare of two equal numbers LE branches and LT does not. -/
theorem blt_not_taken_accepts_z :
    ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨false, true, true, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1008#64, branchMemory⟩) :=
  .bCondNotTaken 4#19 (by decide)

/-- `B.LE` with `imm19 = 4` and N = 1, Z = 0, C = 0, V = 0, the flags of a compare such as 3
with 5. LE (`1101`) is `!(Z == 0 && N == V)`; N and V differ, so LE holds although Z is 0,
and the branch is taken: the PC moves from `0x1004` to `0x1004 + 16 = 0x1014`. With
`ble_taken_accepts_z` this tells LE from a test of Z alone. -/
theorem ble_taken_accepts_lt :
    ExecRel (.bCond 0b1101#4 4#19) ⟨branch0 ⟨true, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x1014#64, branchMemory⟩) :=
  .bCondTaken 4#19 (by decide)

/-- `B.GT` with `imm19 = 4` on the flags of a compare of two equal numbers, N = 0, Z = 1,
C = 1 and V = 0. GT (`1100`) is `Z == 0 && N == V`; Z is 1, so GT does not hold and the
branch is not taken: the PC moves from `0x1004` to `0x1008`. GE (`N == V`) holds on these
flags, so this tells GT from GE. -/
theorem bgt_not_taken_accepts_z :
    ExecRel (.bCond 0b1100#4 4#19) ⟨branch0 ⟨false, true, true, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1008#64, branchMemory⟩) :=
  .bCondNotTaken 4#19 (by decide)

/-- The mistake: GT read as GE, the test of Z left out. GE holds after a compare of two
equal numbers and would take the branch to `0x1014`. GT does not hold, so the rule for the
taken branch does not apply, and the rule that applies gives PC = `0x1008`. -/
theorem bgt_not_taken_rejects_target :
    ¬ ExecRel (.bCond 0b1100#4 4#19) ⟨branch0 ⟨false, true, true, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1014#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim (fun e => absurd e.1 (by decide))
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))

/-- `B.AL` with `imm19 = 4`, whatever the flags: AL (`1110`) always holds, so the branch is
taken and the PC moves from `0x1004` to `0x1014`. -/
theorem bal_taken_accepts (flags : NZCV) :
    ExecRel (.bCond 0b1110#4 4#19) ⟨branch0 flags, branchMemory⟩
      (.retired ⟨(branch0 flags).setPC 0x1014#64, branchMemory⟩) :=
  .bCondTaken 4#19 rfl

/-- The condition `1111` with `imm19 = 4`, whatever the flags: it always holds too. NV
"exists only to provide a valid disassembly of the 0b1111 encoding, otherwise its behavior
is identical to AL" (Arm ARM C1.2.4, Table C1-1, note b, p. C1-350). The PC moves to
`0x1014`. -/
theorem bnv_taken_accepts (flags : NZCV) :
    ExecRel (.bCond 0b1111#4 4#19) ⟨branch0 flags, branchMemory⟩
      (.retired ⟨(branch0 flags).setPC 0x1014#64, branchMemory⟩) :=
  .bCondTaken 4#19 rfl

/-- The mistake: `1110` read as a condition that can fail. `B.AL` never goes on to the next
instruction, whatever the flags: the outcome with PC = `0x1008` is not allowed. -/
theorem bal_rejects_fallthrough (flags : NZCV) :
    ¬ ExecRel (.bCond 0b1110#4 4#19) ⟨branch0 flags, branchMemory⟩
      (.retired ⟨(branch0 flags).setPC 0x1008#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim (fun e => absurd (show (0x1008#64 : BitVec 64) = 0x1014#64 from
      congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd (show true = false from e.1) (by decide))

/-- Whatever state the taken `B.LT` retires with, it differs from the state before in the
PC alone. X0, X1 and X30 are read back as the 64-bit values they had, the whole register
file is the one before, the stack pointer is still `0x8000`, the flags are still N=1 Z=0
C=0 V=0, and the memory is the same. The PC is `0x1014`. -/
theorem blt_taken_pc_only {next : MState}
    (h : ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨true, false, false, false⟩, branchMemory⟩
      (.retired next)) :
    next.core.pc = 0x1014#64 ∧ next.core.readX .w64 0 = 0xDEADBEEFFFFFFFFF#64 ∧
      next.core.readX .w64 1 = 0x1#64 ∧ next.core.readX .w64 30 = 0x4000#64 ∧
      next.core.regs = (branch0 ⟨true, false, false, false⟩).regs ∧
      next.core.readSP .w64 = 0x8000#64 ∧ next.core.nzcv = ⟨true, false, false, false⟩ ∧
      next.memory = branchMemory :=
  h.bCond_inv.elim (fun e => Outcome.retired.inj e.2 ▸
      ⟨by decide, by decide, by decide, by decide, rfl, by decide, by decide, rfl⟩)
    (fun e => absurd e.1 (by decide))

/-! ## ORR

The state `orr0` has X0 = `0xDEADBEEF_FFFFFFFF`, X1 = `0xF0F0F0F0_00FF00FF`, X2 =
`0x0F0F0F0F_0000FFFF`, X3 = `0xAAAAAAAA_55555555`, SP = `0x8000`, the flags N=1 Z=0 C=1 V=1
and the PC at `0x1014`. The state `orrShift0` has X1 = `0x00000000_00000100`, X2 =
`0xC0000000_80000005`, all else zero, and the PC at `0x1014`. -/

/-- `ORR X3, X1, X2` in `orr0`. Upper half: `0xF0F0F0F0 OR 0x0F0F0F0F`, where every bit is
set in exactly one operand, is `0xFFFFFFFF`. Lower half: `0x00FF00FF OR 0x0000FFFF` is
`0x00FFFFFF`. So X3 = `0xFFFFFFFF_00FFFFFF`, and nothing is left of its old value. The
flags stay. The PC moves from `0x1014` to `0x1018`. -/
theorem orr_accepts :
    ExecRel (.logicalShifted .w64 .orr 3 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 3 0xFFFFFFFF00FFFFFF#64).setPC 0x1018#64, branchMemory⟩) :=
  .orr ⟨orr0, branchMemory⟩ .w64 3 1 2 .lsl 0

/-- The mistake: AND in the place of OR. In the upper half no bit is set in both operands,
and in the lower half `0x00FF00FF AND 0x0000FFFF` is `0x000000FF`: X3 would be
`0x00000000_000000FF`. The rule gives `0xFFFFFFFF_00FFFFFF`. -/
theorem orr_rejects_and :
    ¬ ExecRel (.logicalShifted .w64 .orr 3 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 3 0x00000000000000FF#64).setPC 0x1018#64, branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 3) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- The mistake: exclusive OR in the place of OR. The two differ where both operands have
a bit, here in `0x000000FF`: X3 would be `0xFFFFFFFF_00FFFF00`. The rule gives
`0xFFFFFFFF_00FFFFFF`. -/
theorem orr_rejects_eor :
    ¬ ExecRel (.logicalShifted .w64 .orr 3 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 3 0xFFFFFFFF00FFFF00#64).setPC 0x1018#64, branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 3) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR W3, W1, W2` in `orr0`: the 32-bit form reads the lower halves only,
`0x00FF00FF OR 0x0000FFFF = 0x00FFFFFF`, and the 32-bit write clears bits 63:32 of X3,
which held `0xAAAAAAAA`. So X3 = `0x00000000_00FFFFFF`. -/
theorem orr_w32_accepts :
    ExecRel (.logicalShifted .w32 .orr 3 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 3 0x0000000000FFFFFF#64).setPC 0x1018#64, branchMemory⟩) :=
  .orr ⟨orr0, branchMemory⟩ .w32 3 1 2 .lsl 0

/-- The mistake: a 32-bit write that keeps bits 63:32. X3 would be `0xAAAAAAAA_00FFFFFF`.
The rule gives `0x00000000_00FFFFFF`. -/
theorem orr_w32_rejects_upper_kept :
    ¬ ExecRel (.logicalShifted .w32 .orr 3 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 3 0xAAAAAAAA00FFFFFF#64).setPC 0x1018#64, branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 3) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR X0, X1, X2, LSL #4` in `orrShift0`. X2 = `0xC0000000_80000005` shifted left by 4
moves every hex digit one place up and drops the top digit `C`: `0x00000008_00000050`. With
X1 = `0x100`, X0 = `0x00000008_00000150`. -/
theorem orr_lsl_accepts :
    ExecRel (.logicalShifted .w64 .orr 0 1 2 .lsl 4) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x0000000800000150#64).setPC 0x1018#64,
        branchMemory⟩) :=
  .orr ⟨orrShift0, branchMemory⟩ .w64 0 1 2 .lsl 4

/-- The mistake: the shift left out. Without it X0 would be X1 OR X2 =
`0xC0000000_80000105`. The rule gives `0x00000008_00000150`. -/
theorem orr_lsl_rejects_unshifted :
    ¬ ExecRel (.logicalShifted .w64 .orr 0 1 2 .lsl 4) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0xC000000080000105#64).setPC 0x1018#64,
        branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR X0, X1, X2, LSL #36` in `orrShift0`, an amount above 31, which only the 64-bit
form has. Bits 2 and 0 of X2 go to bits 38 and 36, and bits 63, 62 and 31 are shifted out:
`0x00000050_00000000`. With X1 = `0x100`, X0 = `0x00000050_00000100`. With the amount cut
to its low five bits, `LSL #4`, it would be `0x00000008_00000150` (`orr_lsl_accepts`). -/
theorem orr_lsl_accepts_36 :
    ExecRel (.logicalShifted .w64 .orr 0 1 2 .lsl 36) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x0000005000000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  .orr ⟨orrShift0, branchMemory⟩ .w64 0 1 2 .lsl 36

/-- `ORR X0, X1, X2, ROR #3` in `orrShift0`. X2 has bits 63, 62, 31, 2 and 0 set. A
rotation to the right by 3 moves bit `i` to bit `i - 3`, and bits 2 and 0 come back in at
bits 63 and 61: the bits 63, 61, 60, 59 and 28, which is `0xB8000000_10000000`. With X1 =
`0x100`, X0 = `0xB8000000_10000100`. Add/subtract has no such instruction; for ORR the
shift field `11` is ROR. -/
theorem orr_ror_accepts :
    ExecRel (.logicalShifted .w64 .orr 0 1 2 .ror 3) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0xB800000010000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  .orr ⟨orrShift0, branchMemory⟩ .w64 0 1 2 .ror 3

/-- The mistake: a shift to the right in the place of the rotation. The bits 2 and 0 of X2
would be lost and not come back at the top: X0 would be `0x18000000_10000100`. The rule
gives `0xB8000000_10000100`. -/
theorem orr_ror_rejects_lsr :
    ¬ ExecRel (.logicalShifted .w64 .orr 0 1 2 .ror 3) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x1800000010000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR X0, X1, X2, ASR #4` in `orrShift0`. X2 has bits 63, 62, 31, 2 and 0 set. Shifted
right by 4, bits 63, 62 and 31 go to bits 59, 58 and 27, bits 2 and 0 are lost, and the
sign bit, bit 63, is copied into bits 63:60: the bits 63 to 58 and 27, which is
`0xFC000000_08000000`. With X1 = `0x100`, X0 = `0xFC000000_08000100`. -/
theorem orr_asr_accepts :
    ExecRel (.logicalShifted .w64 .orr 0 1 2 .asr 4) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0xFC00000008000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  .orr ⟨orrShift0, branchMemory⟩ .w64 0 1 2 .asr 4

/-- The mistake: zeros shifted in at the top, a logical shift in the place of the
arithmetic one. X0 would be `0x0C000000_08000100`. The rule gives `0xFC000000_08000100`. -/
theorem orr_asr_rejects_lsr :
    ¬ ExecRel (.logicalShifted .w64 .orr 0 1 2 .asr 4) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x0C00000008000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR W0, W1, W2, ASR #4` in `orrShift0`, the word `2a821020`. The shift is on the
32-bit value W2 = `0x80000005`, bits 31, 2 and 0, and the sign bit is bit 31: bit 31 goes
to bit 27, bits 2 and 0 are lost, and bit 31 is copied into bits 31:28, which is
`0xF8000000`. With W1 = `0x100` the result is `0xF8000100`, and the 32-bit write extends it
with zeros: X0 = `0x00000000_F8000100`. -/
theorem orr_asr_w32_accepts :
    ExecRel (.logicalShifted .w32 .orr 0 1 2 .asr 4) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x00000000F8000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  .orr ⟨orrShift0, branchMemory⟩ .w32 0 1 2 .asr 4

/-- The mistake: a logical shift in the place of the arithmetic one, at 32 bits. Without
the copies of bit 31, X0 would be `0x00000000_08000100`. The rule gives
`0x00000000_F8000100`. -/
theorem orr_asr_w32_rejects_lsr :
    ¬ ExecRel (.logicalShifted .w32 .orr 0 1 2 .asr 4) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x0000000008000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR W0, W1, W2, ROR #3` in `orrShift0`. The rotation is within the 32-bit value W2 =
`0x80000005`, bits 31, 2 and 0: bit 31 goes to bit 28, and bits 2 and 0 come back in at
bits 31 and 29, which is `0xB0000000`. With W1 = `0x100` the result is `0xB0000100`, with
bit 31 set, and the 32-bit write extends it with zeros: X0 = `0x00000000_B0000100`. A
rotation of the 64-bit X2, cut to 32 bits afterwards, would give `0x10000100`
(`orr_ror_accepts` has the 64-bit rotation). -/
theorem orr_ror_w32_accepts :
    ExecRel (.logicalShifted .w32 .orr 0 1 2 .ror 3) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x00000000B0000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  .orr ⟨orrShift0, branchMemory⟩ .w32 0 1 2 .ror 3

/-- The mistake: a 32-bit result with bit 31 set written with copies of that bit in bits
63:32. X0 would be `0xFFFFFFFF_B0000100`. The rule gives `0x00000000_B0000100`. -/
theorem orr_ror_w32_rejects_sign_extended :
    ¬ ExecRel (.logicalShifted .w32 .orr 0 1 2 .ror 3) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0xFFFFFFFFB0000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR W0, W1, W2, LSR #31` in `orrShift0`, with the largest 32-bit amount. The shift is
on the 32-bit value W2 = `0x80000005`: shifted right by 31 it is 1, bit 31 alone. With W1 =
`0x100`, X0 = `0x00000000_00000101`. A shift of the 64-bit X2 would bring bits 63 and 62
down into the low half and give `0x80000101`. -/
theorem orr_lsr_w32_accepts :
    ExecRel (.logicalShifted .w32 .orr 0 1 2 .lsr 31) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x0000000000000101#64).setPC 0x1018#64,
        branchMemory⟩) :=
  .orr ⟨orrShift0, branchMemory⟩ .w32 0 1 2 .lsr 31

/-- `ORR WZR, W1, W2` in `orr0`: the destination is register 31, the zero register, so no
register changes, and the stack pointer keeps `0x8000`. Only the PC moves, to `0x1018`. -/
theorem orr_zr_dest_accepts :
    ExecRel (.logicalShifted .w32 .orr 31 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨orr0.setPC 0x1018#64, branchMemory⟩) :=
  .orr ⟨orr0, branchMemory⟩ .w32 31 1 2 .lsl 0

/-- `MOV W0, W1`, that is `ORR W0, WZR, W1`, the word `2a0103e0`, in `orr0`. Register 31 as
the first operand is the zero register, so W0 = `0 OR W1` = `0x00FF00FF`, and the 32-bit
write clears bits 63:32 of X0, which held `0xDEADBEEF`: X0 = `0x00000000_00FF00FF`. The
upper half of X1, `0xF0F0F0F0`, is not copied. -/
theorem mov_w_accepts :
    ExecRel (.logicalShifted .w32 .orr 0 31 1 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 0 0x0000000000FF00FF#64).setPC 0x1018#64, branchMemory⟩) :=
  .orr ⟨orr0, branchMemory⟩ .w32 0 31 1 .lsl 0

/-- The mistake: register 31 read as the stack pointer. SP is `0x8000`, and
`0x00008000 OR 0x00FF00FF` is `0x00FF80FF`. The rule reads the zero register and gives
`0x00FF00FF`. -/
theorem mov_w_rejects_sp :
    ¬ ExecRel (.logicalShifted .w32 .orr 0 31 1 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 0 0x0000000000FF80FF#64).setPC 0x1018#64, branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR X3, X1, XZR` in `orr0`: register 31 as the second operand is the zero register
too, so X3 = `X1 OR 0` = `0xF0F0F0F0_00FF00FF`, a copy of X1. -/
theorem orr_zr_rm_accepts :
    ExecRel (.logicalShifted .w64 .orr 3 1 31 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 3 0xF0F0F0F000FF00FF#64).setPC 0x1018#64, branchMemory⟩) :=
  .orr ⟨orr0, branchMemory⟩ .w64 3 1 31 .lsl 0

/-- The mistake: register 31 as the second operand read as the stack pointer. SP is
`0x8000`, and `0x00FF00FF OR 0x00008000` is `0x00FF80FF`: X3 would be
`0xF0F0F0F0_00FF80FF`. The rule gives `0xF0F0F0F0_00FF00FF`. -/
theorem orr_zr_rm_rejects_sp :
    ¬ ExecRel (.logicalShifted .w64 .orr 3 1 31 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 3 0xF0F0F0F000FF80FF#64).setPC 0x1018#64, branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 3) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `MOV X1, X0`, that is `ORR X1, XZR, X0`, the word `aa0003e1`, in `orr0`: at 64 bits all
of X0 is copied, X1 = `0xDEADBEEF_FFFFFFFF`. -/
theorem mov_x_accepts :
    ExecRel (.logicalShifted .w64 .orr 1 31 0 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 1 0xDEADBEEFFFFFFFFF#64).setPC 0x1018#64, branchMemory⟩) :=
  .orr ⟨orr0, branchMemory⟩ .w64 1 31 0 .lsl 0

/-- Whatever state the `ORR X3, X1, X2` in `orr0` retires with, the flags are those before
it, N=1 Z=0 C=1 V=1: ORR does not write them. -/
theorem orr_keeps_flags {next : MState}
    (h : ExecRel (.logicalShifted .w64 .orr 3 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired next)) : next.core.nzcv = ⟨true, false, true, true⟩ :=
  congrArg (·.core.nzcv) (Outcome.retired.inj h.orr_inv)

/-- The mistake: ORR treated as an instruction that sets the flags from its result, as
ANDS does. The result `0xFFFFFFFF_00FFFFFF` is negative and not zero, which would give
N=1 Z=0 C=0 V=0. The rule leaves the flags at N=1 Z=0 C=1 V=1. The register and the PC of
the wrong outcome are the right ones; only the flags differ. -/
theorem orr_rejects_flags_written :
    ¬ ExecRel (.logicalShifted .w64 .orr 3 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨((orr0.writeX .w64 3 0xFFFFFFFF00FFFFFF#64).setNZCV
        ⟨true, false, false, false⟩).setPC 0x1018#64, branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.nzcv) (Outcome.retired.inj h.orr_inv)) (by decide)

/-! ## LDRB

The memory is `loadMemory` and the states are `loadCore` of
`Silmaril.Machine.AArch64.Step.Examples.Defs`, with the registers an example needs written
first. In `loadCore sp pc` register Xi holds `0xA5A5A5A5_A5A5A500 + i`, and the flags are
N=1 Z=0 C=1 V=0. The data bytes are `68 ff 00 80 01 …` from `0x2000`, `5a` at `0x1800`,
`a7` at `0x2800`, and `3c 99 02 03 04 05 …` from `0x8000`.

An accepting example names the byte that is loaded; the premise of the rule, that the load
gives this byte, is a fact about the memory, proved by the recipe. -/

/-- LDRB with an unsigned offset, when the byte at the address is known: the only outcome
the rules allow is the one of the rule `ldrbOffset` with that byte. From
`ExecRel.ldrb_offset_inv`: the rule for the failed load is excluded by its premise. The
rejecting examples use it. -/
theorem ldrb_offset_only {m : MState} {o : Outcome} {rt rn : Reg} {imm12 : BitVec 12}
    {byte : BitVec 8}
    (loaded : loadByte m.memory (m.core.readXSP .w64 rn + BitVec.ofNat 64 imm12.toNat) =
      some byte)
    (h : ExecRel (.loadStoreImm .ldrb rt rn (.unsignedOffset imm12)) m o) :
    o = .retired ⟨(m.core.writeX .w32 rt (BitVec.ofNat 32 byte.toNat)).setPC (m.core.pc + 4),
      m.memory⟩ := by
  rcases h.ldrb_offset_inv with ⟨_, loaded', rfl⟩ | ⟨failed, _⟩
  · rw [Option.some.inj (loaded'.symm.trans loaded)]
  · exact nomatch failed.symm.trans loaded

/-- LDRB with pre-index, when the byte at the address is known: the only outcome the rules
allow is the one of the rule `ldrbPre` with that byte. From `ExecRel.ldrb_pre_inv`. -/
theorem ldrb_pre_only {m : MState} {o : Outcome} {rt rn : Reg} {imm9 : BitVec 9}
    {byte : BitVec 8}
    (loaded : loadByte m.memory (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt) =
      some byte)
    (h : ExecRel (.loadStoreImm .ldrb rt rn (.preIndex imm9)) m o) :
    o = .retired ⟨((m.core.writeX .w32 rt (BitVec.ofNat 32 byte.toNat)).writeXSP .w64 rn
      (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)).setPC (m.core.pc + 4),
      m.memory⟩ := by
  rcases h.ldrb_pre_inv with ⟨_, loaded', rfl⟩ | ⟨failed, _⟩
  · rw [Option.some.inj (loaded'.symm.trans loaded)]
  · exact nomatch failed.symm.trans loaded

/-- LDRB with post-index, when the byte at the base is known: the only outcome the rules
allow is the one of the rule `ldrbPost` with that byte. From `ExecRel.ldrb_post_inv`. -/
theorem ldrb_post_only {m : MState} {o : Outcome} {rt rn : Reg} {imm9 : BitVec 9}
    {byte : BitVec 8} (loaded : loadByte m.memory (m.core.readXSP .w64 rn) = some byte)
    (h : ExecRel (.loadStoreImm .ldrb rt rn (.postIndex imm9)) m o) :
    o = .retired ⟨((m.core.writeX .w32 rt (BitVec.ofNat 32 byte.toNat)).writeXSP .w64 rn
      (m.core.readXSP .w64 rn + BitVec.ofInt 64 imm9.toInt)).setPC (m.core.pc + 4),
      m.memory⟩ := by
  rcases h.ldrb_post_inv with ⟨_, loaded', rfl⟩ | ⟨failed, _⟩
  · rw [Option.some.inj (loaded'.symm.trans loaded)]
  · exact nomatch failed.symm.trans loaded

/-- LDRB with an unsigned offset, when the load at the address fails: the only outcome
the rules allow is `dataFault`, whatever the target register is. From
`ExecRel.ldrb_offset_inv`: the rule for the load that succeeds is excluded by its
premise. -/
theorem ldrb_offset_fault_only {m : MState} {o : Outcome} {rt rn : Reg} {imm12 : BitVec 12}
    (failed : loadByte m.memory (m.core.readXSP .w64 rn + BitVec.ofNat 64 imm12.toNat) = none)
    (h : ExecRel (.loadStoreImm .ldrb rt rn (.unsignedOffset imm12)) m o) : o = .dataFault := by
  rcases h.ldrb_offset_inv with ⟨_, loaded, _⟩ | ⟨_, rfl⟩
  · exact nomatch failed.symm.trans loaded
  · rfl

/-- `LDRB W2, [X1, #-1]!`, the word `385ffc22`, with X1 = `0x2004`: pre-index with
`imm9 = 0x1FF`, which is `-1` as a signed 9-bit number. The address is `0x2004 - 1 =
0x2003`, where the byte is `80`. X2 = `0x00000000_00000080`: the byte has its top bit set
and is extended with zeros. Then X1 gets the address, `0x2003`. The PC moves from `0x1000`
to `0x1004`. -/
theorem ldrb_pre_negative_accepts :
    ExecRel (.loadStoreImm .ldrb 2 1 (.preIndex 0x1ff#9))
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x2004#64, loadMemory⟩
      (.retired ⟨((((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x2004#64).writeX .w64 2
        0x80#64).writeX .w64 1 0x2003#64).setPC 0x1004#64, loadMemory⟩) :=
  .ldrbPre (byte := 0x80#8) 2 1 0x1ff#9 (by simp only [aarch64_image]; decide)

/-- The mistake: `imm9` extended with zeros, not with the sign bit. The address would be
`0x2004 + 0x1ff = 0x2203`, where nothing is mapped, and the load would fail. The rules read
`0x2003`, where the byte is `80`, so `dataFault` is not allowed. -/
theorem ldrb_pre_negative_rejects_dataFault :
    ¬ ExecRel (.loadStoreImm .ldrb 2 1 (.preIndex 0x1ff#9))
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x2004#64, loadMemory⟩ .dataFault :=
  fun h => Outcome.noConfusion
    (ldrb_pre_only (byte := 0x80#8) (by simp only [aarch64_image]; decide) h)

/-- `LDRB W3, [X4], #-1`, the word `385ff483`, with X4 = `0x2004`: post-index. The address
is `0x2004` itself, where the byte is `01`, so X3 = `0x01`; then X4 gets `0x2004 - 1 =
0x2003`. With `ldrb_pre_negative_accepts`: the same base and the same offset, and the
other byte. -/
theorem ldrb_post_negative_accepts :
    ExecRel (.loadStoreImm .ldrb 3 4 (.postIndex 0x1ff#9))
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 4 0x2004#64, loadMemory⟩
      (.retired ⟨((((loadCore 0x8000#64 0x1000#64).writeX .w64 4 0x2004#64).writeX .w64 3
        0x01#64).writeX .w64 4 0x2003#64).setPC 0x1004#64, loadMemory⟩) :=
  .ldrbPost (byte := 0x01#8) 3 4 0x1ff#9 (by simp only [aarch64_image]; decide)

/-- `LDRB W3, [X1], #-256`, the word `38500423`, with X1 = `0x2000`: post-index with
`imm9 = 0x100`, the smallest offset. X3 = `0x68`, the byte at `0x2000`, and X1 becomes
`0x2000 - 0x100 = 0x1f00`. -/
theorem ldrb_post_smallest_accepts :
    ExecRel (.loadStoreImm .ldrb 3 1 (.postIndex 0x100#9))
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x2000#64, loadMemory⟩
      (.retired ⟨((((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x2000#64).writeX .w64 3
        0x68#64).writeX .w64 1 0x1f00#64).setPC 0x1004#64, loadMemory⟩) :=
  .ldrbPost (byte := 0x68#8) 3 1 0x100#9 (by simp only [aarch64_image]; decide)

/-- `LDRB W3, [X1], #255`, the word `384ff423`, with X1 = `0x2000`: post-index with
`imm9 = 0x0FF`, the largest offset. X3 = `0x68`, and X1 becomes `0x2000 + 0xff =
0x20ff`. -/
theorem ldrb_post_largest_accepts :
    ExecRel (.loadStoreImm .ldrb 3 1 (.postIndex 0x0ff#9))
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x2000#64, loadMemory⟩
      (.retired ⟨((((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x2000#64).writeX .w64 3
        0x68#64).writeX .w64 1 0x20ff#64).setPC 0x1004#64, loadMemory⟩) :=
  .ldrbPost (byte := 0x68#8) 3 1 0x0ff#9 (by simp only [aarch64_image]; decide)

/-- `LDRB W0, [X1, #2048]`, the word `39600020`, with X1 = `0x2000`: unsigned offset with
`imm12 = 0x800`, whose top bit is set. The address is `0x2000 + 0x800 = 0x2800`, where the
byte is `a7`, so X0 = `0xA7`. X1 is not written. -/
theorem ldrb_offset_high_accepts :
    ExecRel (.loadStoreImm .ldrb 0 1 (.unsignedOffset 0x800#12))
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x2000#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x2000#64).writeX .w64 0
        0xA7#64).setPC 0x1004#64, loadMemory⟩) :=
  .ldrbOffset (byte := 0xA7#8) 0 1 0x800#12 (by simp only [aarch64_image]; decide)

/-- The mistake: `imm12` read as a signed number. `0x800` would be `-2048`, and the address
`0x2000 - 0x800 = 0x1800`, where a readable byte `5a` lies, so the load would not fail and
X0 would be `0x5A`. The rules give X0 = `0xA7`. -/
theorem ldrb_offset_high_rejects_signed :
    ¬ ExecRel (.loadStoreImm .ldrb 0 1 (.unsignedOffset 0x800#12))
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x2000#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x2000#64).writeX .w64 0
        0x5A#64).setPC 0x1004#64, loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj
    (ldrb_offset_only (byte := 0xA7#8) (by simp only [aarch64_image]; decide) h))) (by decide)

/-- `LDRB W0, [X1, #4095]`, the word `397ffc20`, with X1 = `0x1801`: the largest unsigned
offset. The address is `0x1801 + 0xfff = 0x2800`, and X0 = `0xA7`. -/
theorem ldrb_offset_largest_accepts :
    ExecRel (.loadStoreImm .ldrb 0 1 (.unsignedOffset 0xfff#12))
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x1801#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x1801#64).writeX .w64 0
        0xA7#64).setPC 0x1004#64, loadMemory⟩) :=
  .ldrbOffset (byte := 0xA7#8) 0 1 0xfff#12 (by simp only [aarch64_image]; decide)

/-- `LDRB W0, [SP, #5]`, the word `394017e0`, with SP = `0x8000`: register 31 as the base
is the stack pointer. The address is `0x8005`, where the byte is `05`, so X0 = `0x05`. The
stack pointer is not written. -/
theorem ldrb_offset_sp_accepts :
    ExecRel (.loadStoreImm .ldrb 0 31 (.unsignedOffset 5#12))
      ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x05#64).setPC 0x1004#64,
        loadMemory⟩) :=
  .ldrbOffset (byte := 0x05#8) 0 31 5#12 (by simp only [aarch64_image]; decide)

/-- `LDRB W0, [SP, #16]!`, the word `38410fe0`, with SP = `0x7ff0`: pre-index with the
stack pointer as the base. The address is `0x7ff0 + 16 = 0x8000`, where the byte is `3c`,
so X0 = `0x3C`; then the stack pointer gets that address, `0x8000`. -/
theorem ldrb_pre_sp_accepts :
    ExecRel (.loadStoreImm .ldrb 0 31 (.preIndex 0x010#9))
      ⟨loadCore 0x7ff0#64 0x1000#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x3C#64).writeSP .w64
        0x8000#64).setPC 0x1004#64, loadMemory⟩) :=
  .ldrbPre (byte := 0x3C#8) 0 31 0x010#9 (by simp only [aarch64_image]; decide)

/-- `LDRB WZR, [SP], #1`, the word `384017ff`, with SP = `0x8000`: both register fields
are 31. The base is the stack pointer and the target is the zero register: the byte at
`0x8000` is read and dropped, and the stack pointer becomes `0x8001`. No X register
changes. -/
theorem ldrb_post_zr_sp_accepts :
    ExecRel (.loadStoreImm .ldrb 31 31 (.postIndex 1#9))
      ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeSP .w64 0x8001#64).setPC 0x1004#64,
        loadMemory⟩) :=
  .ldrbPost (byte := 0x3C#8) 31 31 1#9 (by simp only [aarch64_image]; decide)

/-- `LDRB WZR, [SP, #1]!`, the word `38401fff`, with SP = `0x8000`: the same with
pre-index. The byte at `0x8001` (`99`) is read and dropped, and the stack pointer becomes
`0x8001`. -/
theorem ldrb_pre_zr_sp_accepts :
    ExecRel (.loadStoreImm .ldrb 31 31 (.preIndex 1#9))
      ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeSP .w64 0x8001#64).setPC 0x1004#64,
        loadMemory⟩) :=
  .ldrbPre (byte := 0x99#8) 31 31 1#9 (by simp only [aarch64_image]; decide)

/-- `LDRB W5, [X7, #3]`, the word `39400ce5`, with X7 = `0x2000`: three different values
in the three fields. The address is `0x2003`, where the byte is `80`, so X5 =
`0x00000000_00000080`. -/
theorem ldrb_offset_fields_accepts :
    ExecRel (.loadStoreImm .ldrb 5 7 (.unsignedOffset 3#12))
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 7 0x2000#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 7 0x2000#64).writeX .w64 5
        0x80#64).setPC 0x1004#64, loadMemory⟩) :=
  .ldrbOffset (byte := 0x80#8) 5 7 3#12 (by simp only [aarch64_image]; decide)

/-- `LDRB W1, [X1]`, the word `39400021`, with X1 = `0x2003`: the base register is also
the target. Without writeback this is defined: the address is read from X1 first, the byte
there is `80`, and X1 becomes `0x80`. -/
theorem ldrb_offset_same_register_accepts :
    ExecRel (.loadStoreImm .ldrb 1 1 (.unsignedOffset 0#12))
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x2003#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x2003#64).writeX .w64 1
        0x80#64).setPC 0x1004#64, loadMemory⟩) :=
  .ldrbOffset (byte := 0x80#8) 1 1 0#12 (by simp only [aarch64_image]; decide)

/-! ## CBZ and CBNZ -/

/-- `CBZ WZR` with `imm19 = 3`, the word `3400007f`: register 31 is the zero register, so
the branch is taken, and the PC moves from `0x1000` to `0x1000 + 12 = 0x100c`. The stack
pointer holds `0x8000`, which is not zero. -/
theorem cbz_zr_accepts :
    ExecRel (.compareBranch .w32 .cbz 31 3#19) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨(loadCore 0x8000#64 0x1000#64).setPC 0x100c#64, loadMemory⟩) :=
  .cbzTaken .w32 31 3#19 (by decide)

/-- The mistake: register 31 read as the stack pointer. SP is `0x8000`, not zero, so the
branch would not be taken and the PC would be `0x1004`. The rules give `0x100c`. -/
theorem cbz_zr_rejects_sp :
    ¬ ExecRel (.compareBranch .w32 .cbz 31 3#19) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨(loadCore 0x8000#64 0x1000#64).setPC 0x1004#64, loadMemory⟩) :=
  fun h => h.cbz_inv.elim
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- `CBNZ XZR` with `imm19 = 0x7FFFD`, the word `b5ffffbf`: the zero register is zero, so
the branch is not taken, and the PC moves from `0x1000` to `0x1004`. The offset, `-12`, is
not used. -/
theorem cbnz_zr_accepts :
    ExecRel (.compareBranch .w64 .cbnz 31 0x7fffd#19)
      ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨(loadCore 0x8000#64 0x1000#64).setPC 0x1004#64, loadMemory⟩) :=
  .cbnzNotTaken .w64 31 0x7fffd#19 (by decide)

/-- `CBZ X1` with `imm19 = 0`, the word `b4000001`, and X1 = `0xFFFFFFFF_00000000`: the
64-bit form tests all 64 bits, and the upper half is not zero. The branch is not taken:
the PC moves from `0x1000` to `0x1004`. -/
theorem cbz_x_upper_accepts :
    ExecRel (.compareBranch .w64 .cbz 1 0#19)
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 1 0xFFFFFFFF00000000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0xFFFFFFFF00000000#64).setPC
        0x1004#64, loadMemory⟩) :=
  .cbzNotTaken .w64 1 0#19 (by decide)

/-- The mistake: the 64-bit form testing bits 31:0 only. The low half of X1 is zero, so the
branch would be taken, to the instruction itself at `0x1000`. The rules give `0x1004`. -/
theorem cbz_x_upper_rejects_taken :
    ¬ ExecRel (.compareBranch .w64 .cbz 1 0#19)
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 1 0xFFFFFFFF00000000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0xFFFFFFFF00000000#64).setPC
        0x1000#64, loadMemory⟩) :=
  fun h => h.cbz_inv.elim (fun e => absurd e.1 (by decide))
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))

/-- The same `CBZ X1` with X1 = 0: the branch is taken, with the offset 0, to the
instruction itself. The PC stays `0x1000`, as the target of a taken branch and not as a PC
that was not advanced. -/
theorem cbz_x_self_accepts :
    ExecRel (.compareBranch .w64 .cbz 1 0#19)
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0#64).setPC 0x1000#64,
        loadMemory⟩) :=
  .cbzTaken .w64 1 0#19 (by decide)

/-- `CBNZ X3` with `imm19 = 2`, the word `b5000043`, and X3 = `0x00000001_00000000`: the
64-bit form sees bit 32, so the register is not zero and the branch is taken. The PC moves
from `0x1000` to `0x1008`. -/
theorem cbnz_x_upper_accepts :
    ExecRel (.compareBranch .w64 .cbnz 3 2#19)
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 3 0x100000000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 3 0x100000000#64).setPC
        0x1008#64, loadMemory⟩) :=
  .cbnzTaken .w64 3 2#19 (by decide)

/-- `CBNZ W2` with `imm19 = 0x7FFFB`, the word `35ffff62`, and X2 = `0x80000000`: bit 31
alone is set, and the register is not zero. `0x7FFFB` is `-5` as a signed 19-bit number,
so the offset is `-20` and the PC moves from `0x1000` to `0x1000 - 20 = 0xfec`. -/
theorem cbnz_w_backward_accepts :
    ExecRel (.compareBranch .w32 .cbnz 2 0x7fffb#19)
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 2 0x80000000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 2 0x80000000#64).setPC
        0xfec#64, loadMemory⟩) :=
  .cbnzTaken .w32 2 0x7fffb#19 (by decide)

/-- `CBNZ X30` with `imm19 = 4`, the word `b500009e`: X30 holds `0xA5A5A5A5_A5A5A51E`,
which is not zero, so the branch is taken to `0x1000 + 16 = 0x1010`. Register 30 is an
ordinary register here, not the link register. -/
theorem cbnz_x30_accepts :
    ExecRel (.compareBranch .w64 .cbnz 30 4#19) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨(loadCore 0x8000#64 0x1000#64).setPC 0x1010#64, loadMemory⟩) :=
  .cbnzTaken .w64 30 4#19 (by decide)

/-! ## MOVZ -/

/-- `MOVZ X1, #0x8001`, the word `d2900021`: `hw = 0`, so X1 = `0x8001 * 2^0`, which is
`0x00000000_00008001`. Nothing of the old value `0xA5A5A5A5_A5A5A501` is left. The flags
stay, and the PC moves from `0x1000` to `0x1004`. -/
theorem movz_x_accepts :
    ExecRel (.moveWide .w64 .movz 1 0x8001#16 0#2) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0000000000008001#64).setPC
        0x1004#64, loadMemory⟩) :=
  .movz ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ .w64 1 0x8001#16 0#2

/-- `MOVZ W1, #0x8001`, the word `52900021`: the same value at 32 bits. The 32-bit write
clears bits 63:32, so X1 is `0x00000000_00008001` here too. -/
theorem movz_w_accepts :
    ExecRel (.moveWide .w32 .movz 1 0x8001#16 0#2) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0000000000008001#64).setPC
        0x1004#64, loadMemory⟩) :=
  .movz ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ .w32 1 0x8001#16 0#2

/-- The mistake: the immediate sign-extended. `0x8001` has its top bit set; extended with
ones it would be `0xFFFFFFFF_FFFF8001`. The rule gives `0x00000000_00008001`. -/
theorem movz_w_rejects_sign_extended :
    ¬ ExecRel (.moveWide .w32 .movz 1 0x8001#16 0#2)
      ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0xFFFFFFFFFFFF8001#64).setPC
        0x1004#64, loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 1) (Outcome.retired.inj h.movz_inv)) (by decide)

/-- `MOVZ W1, #0x8001, LSL #16`, the word `52b00021`: `hw = 1`, so the value is
`0x8001 * 2^16 = 0x80010000`, and X1 = `0x00000000_80010000`. Bit 31 is set and bits 63:32
are zero: the 32-bit write extends with zeros. -/
theorem movz_w_shifted_accepts :
    ExecRel (.moveWide .w32 .movz 1 0x8001#16 1#2) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0000000080010000#64).setPC
        0x1004#64, loadMemory⟩) :=
  .movz ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ .w32 1 0x8001#16 1#2

/-- The mistake: a shift by `hw`, not by `16 * hw`. `0x8001` shifted left by 1 is
`0x00010002`. The rule gives `0x80010000`. -/
theorem movz_w_shifted_rejects_shift_by_hw :
    ¬ ExecRel (.moveWide .w32 .movz 1 0x8001#16 1#2)
      ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0000000000010002#64).setPC
        0x1004#64, loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 1) (Outcome.retired.inj h.movz_inv)) (by decide)

/-- The mistake: the 32-bit result sign-extended to 64 bits. Bit 31 of `0x80010000` is
set; extended with ones X1 would be `0xFFFFFFFF_80010000`. The rule gives
`0x00000000_80010000`. -/
theorem movz_w_shifted_rejects_sign_extended :
    ¬ ExecRel (.moveWide .w32 .movz 1 0x8001#16 1#2)
      ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0xFFFFFFFF80010000#64).setPC
        0x1004#64, loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 1) (Outcome.retired.inj h.movz_inv)) (by decide)

/-- The mistake: a 32-bit write that keeps bits 63:32. X1 held `0xA5A5A5A5_A5A5A501`; with
the upper half kept it would be `0xA5A5A5A5_80010000`. The rule gives
`0x00000000_80010000`. -/
theorem movz_w_shifted_rejects_upper_kept :
    ¬ ExecRel (.moveWide .w32 .movz 1 0x8001#16 1#2)
      ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0xA5A5A5A580010000#64).setPC
        0x1004#64, loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 1) (Outcome.retired.inj h.movz_inv)) (by decide)

/-- `MOVZ X1, #0x8001, LSL #32`, the word `d2d00021`: `hw = 2`, so X1 =
`0x8001 * 2^32 = 0x00008001_00000000`. -/
theorem movz_x_shift32_accepts :
    ExecRel (.moveWide .w64 .movz 1 0x8001#16 2#2) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0000800100000000#64).setPC
        0x1004#64, loadMemory⟩) :=
  .movz ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ .w64 1 0x8001#16 2#2

/-- `MOVZ X1, #0x8001, LSL #48`, the word `d2f00021`: `hw = 3`, so X1 =
`0x8001 * 2^48 = 0x80010000_00000000`. The top bit of the immediate is bit 63. -/
theorem movz_x_shift48_accepts :
    ExecRel (.moveWide .w64 .movz 1 0x8001#16 3#2) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x8001000000000000#64).setPC
        0x1004#64, loadMemory⟩) :=
  .movz ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ .w64 1 0x8001#16 3#2

/-- `MOVZ XZR, #0x5`, the word `d28000bf`: register 31 as the destination is the zero
register, so nothing is written. Only the PC changes; the stack pointer stays `0x8000`. -/
theorem movz_x_zr_accepts :
    ExecRel (.moveWide .w64 .movz 31 5#16 0#2) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨(loadCore 0x8000#64 0x1000#64).setPC 0x1004#64, loadMemory⟩) :=
  .movz ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ .w64 31 5#16 0#2

/-- `MOVZ WZR, #0xFFFF, LSL #16`, the word `52bfffff`: the same at 32 bits. Only the PC
changes. -/
theorem movz_w_zr_accepts :
    ExecRel (.moveWide .w32 .movz 31 0xffff#16 1#2) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨(loadCore 0x8000#64 0x1000#64).setPC 0x1004#64, loadMemory⟩) :=
  .movz ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ .w32 31 0xffff#16 1#2

/-- `MOVZ X2, #0xFFFF, LSL #48`, the word `d2ffffe2`: the largest immediate at the largest
shift, X2 = `0xFFFF0000_00000000`. -/
theorem movz_x_largest_accepts :
    ExecRel (.moveWide .w64 .movz 2 0xffff#16 3#2) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 2 0xFFFF000000000000#64).setPC
        0x1004#64, loadMemory⟩) :=
  .movz ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ .w64 2 0xffff#16 3#2

/-- `MOVZ X2, #0x1, LSL #32`, the word `d2c00022`: X2 = `2^32 = 0x00000001_00000000`. -/
theorem movz_x_bit32_accepts :
    ExecRel (.moveWide .w64 .movz 2 1#16 2#2) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 2 0x0000000100000000#64).setPC
        0x1004#64, loadMemory⟩) :=
  .movz ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ .w64 2 1#16 2#2

/-- `MOVZ X0, #0xBEEF`, the word `d297dde0`: X0 = `0x00000000_0000BEEF`. -/
theorem movz_x_beef_accepts :
    ExecRel (.moveWide .w64 .movz 0 0xbeef#16 0#2) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x000000000000BEEF#64).setPC
        0x1004#64, loadMemory⟩) :=
  .movz ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ .w64 0 0xbeef#16 0#2

/-- `MOVZ X1, #0x1234, LSL #48`, the word `d2e24681`: X1 = `0x12340000_00000000`. -/
theorem movz_x_1234_accepts :
    ExecRel (.moveWide .w64 .movz 1 0x1234#16 3#2) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x1234000000000000#64).setPC
        0x1004#64, loadMemory⟩) :=
  .movz ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ .w64 1 0x1234#16 3#2

/-- `MOVZ X0, #0`, the word `d2800000` of `strlen`, which the assembler writes
`MOV X0, #0`: X0, which held `0xA5A5A5A5_A5A5A500`, becomes 0. -/
theorem movz_x_zero_accepts :
    ExecRel (.moveWide .w64 .movz 0 0#16 0#2) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x0#64).setPC 0x1004#64,
        loadMemory⟩) :=
  .movz ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ .w64 0 0#16 0#2

/-! ## NOP -/

/-- `NOP`, the word `d503201f`: only the PC changes, from `0x1000` to `0x1004`. -/
theorem nop_accepts :
    ExecRel .nop ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨(loadCore 0x8000#64 0x1000#64).setPC 0x1004#64, loadMemory⟩) :=
  .nop ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩

/-- The mistake: an instruction that does nothing at all. With the PC still at `0x1000`
the machine would run the NOP for ever. The rule gives PC = `0x1004`. -/
theorem nop_rejects_pc_not_advanced :
    ¬ ExecRel .nop ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.pc) (Outcome.retired.inj h.nop_inv)) (by decide)

/-! ## Far targets and addresses that wrap -/

/-- `CBZ WZR` with `imm19 = 0x100`, the word `3400201f`, at `0x1000`: the offset is
`4 * 0x100 = 0x400`, and the PC becomes `0x1400`. -/
theorem cbz_far_accepts :
    ExecRel (.compareBranch .w32 .cbz 31 0x100#19) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨(loadCore 0x8000#64 0x1000#64).setPC 0x1400#64, loadMemory⟩) :=
  .cbzTaken .w32 31 0x100#19 (by decide)

/-- `CBZ XZR` with `imm19 = 0x40000`, the word `b480001f`, at `0x200000`: `imm19` is
`-2^18` as a signed number, the offset is `-2^20 = -0x100000`, the largest backward branch,
and the PC becomes `0x100000`. -/
theorem cbz_largest_backward_accepts :
    ExecRel (.compareBranch .w64 .cbz 31 0x40000#19)
      ⟨loadCore 0x8000#64 0x200000#64, loadMemory⟩
      (.retired ⟨(loadCore 0x8000#64 0x200000#64).setPC 0x100000#64, loadMemory⟩) :=
  .cbzTaken .w64 31 0x40000#19 (by decide)

/-- `CBNZ X30` with `imm19 = 0x3FFFF`, the word `b57ffffe`, at `0x1000`: X30 is not zero.
The offset is `4 * (2^18 - 1) = 0xffffc`, the largest forward branch, and the PC becomes
`0x100ffc`. -/
theorem cbnz_largest_forward_accepts :
    ExecRel (.compareBranch .w64 .cbnz 30 0x3ffff#19)
      ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨(loadCore 0x8000#64 0x1000#64).setPC 0x100ffc#64, loadMemory⟩) :=
  .cbnzTaken .w64 30 0x3ffff#19 (by decide)

/-- `CBZ XZR` with `imm19 = 0x7FFFF`, the word `b4ffffff`, at PC 0: the offset is `-4`, and
the target wraps below zero to `0xFFFFFFFF_FFFFFFFC`. -/
theorem cbz_wraps_accepts :
    ExecRel (.compareBranch .w64 .cbz 31 0x7ffff#19) ⟨loadCore 0x8000#64 0x0#64, loadMemory⟩
      (.retired ⟨(loadCore 0x8000#64 0x0#64).setPC 0xFFFFFFFFFFFFFFFC#64, loadMemory⟩) :=
  .cbzTaken .w64 31 0x7ffff#19 (by decide)

/-- `MOVZ X1, #0x8001, LSL #16`, the word `d2b00021`: the 64-bit form with `hw = 1`. X1 =
`0x8001 * 2^16 = 0x00000000_80010000`, the same value as the 32-bit form gives
(`movz_w_shifted_accepts`). -/
theorem movz_x_shifted_accepts :
    ExecRel (.moveWide .w64 .movz 1 0x8001#16 1#2) ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0000000080010000#64).setPC
        0x1004#64, loadMemory⟩) :=
  .movz ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ .w64 1 0x8001#16 1#2

/-- `LDRB W2, [X1, #-1]!`, the word `385ffc22`, with X1 = 0, in the first example memory
`memory`: the address `0 - 1` wraps to `0xFFFFFFFF_FFFFFFFF`, the last byte of the address
space, which is mapped and readable there and holds `d6`. X2 = `0xD6`, and X1 becomes
`0xFFFFFFFF_FFFFFFFF`. The offset `-1` is the 64-bit vector of all ones, and the sum is on
64 bits. -/
theorem ldrb_pre_wraps_accepts :
    ExecRel (.loadStoreImm .ldrb 2 1 (.preIndex 0x1ff#9))
      ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0#64, memory⟩
      (.retired ⟨((((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0#64).writeX .w64 2
        0xD6#64).writeX .w64 1 0xFFFFFFFFFFFFFFFF#64).setPC 0x1004#64, memory⟩) :=
  .ldrbPre (byte := 0xD6#8) 2 1 0x1ff#9 (by simp only [aarch64_image]; decide)

/-! ## BRK -/

/-- `BRK #0xffff`, in any state: the outcome is `trapped` with the immediate, the largest
one. The rule has no premise. -/
theorem brk_accepts (m : MState) : ExecRel (.brk 0xffff#16) m (.trapped 0xffff#16) :=
  .brk m _

/-- `BRK #0`, in any state: `trapped 0`. An immediate of zero is still a trap. -/
theorem brk_zero_accepts (m : MState) : ExecRel (.brk 0#16) m (.trapped 0#16) := .brk m _

/-- The mistake: BRK treated as an instruction that advances the PC and retires. For every
immediate, every state and every next state, the rules do not allow `retired`: the only
outcome is `trapped` (`ExecRel.brk_inv`). -/
theorem brk_rejects_retired (m next : MState) (imm16 : BitVec 16) :
    ¬ ExecRel (.brk imm16) m (.retired next) :=
  fun h => nomatch h.brk_inv

/-! ## ADD (immediate) -/

/-- `ADD X0, X1, #16` with X1 = `0xA5A5A5A5_A5A5A501`: an X register as the source. X0 =
`0xA5A5A5A5_A5A5A501 + 16 = 0xA5A5A5A5_A5A5A511`, and the PC moves from `0x1000` to
`0x1004`. Nothing else changes. -/
theorem addImm_x_source_accepts :
    ExecRel (.addSubImm .w64 .add 0 1 16#12 false) ⟨loadCore 0x7ff0#64 0x1000#64, storeMemory⟩
      (.retired ⟨((loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0xA5A5A5A5A5A5A511#64).setPC
        0x1004#64, storeMemory⟩) :=
  .addImm _ .w64 0 1 16#12 false

/-- `ADD X0, X0, #1, LSL #12` with X0 = `0xA5A5A5A5_A5A5A500`: `imm12 = 1` with the shift,
so 4096 = `0x1000` is added and X0 = `0xA5A5A5A5_A5A5B500`. -/
theorem addImm_shifted_accepts :
    ExecRel (.addSubImm .w64 .add 0 0 1#12 true) ⟨loadCore 0x7ff0#64 0x1000#64, storeMemory⟩
      (.retired ⟨((loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0xA5A5A5A5A5A5B500#64).setPC
        0x1004#64, storeMemory⟩) :=
  .addImm _ .w64 0 0 1#12 true

/-- The mistake: the immediate not shifted. With 1 added in place of 4096, X0 would be
`0xA5A5A5A5_A5A5A501`. The rule gives `0xA5A5A5A5_A5A5B500`. -/
theorem addImm_shifted_rejects_unshifted :
    ¬ ExecRel (.addSubImm .w64 .add 0 0 1#12 true) ⟨loadCore 0x7ff0#64 0x1000#64, storeMemory⟩
      (.retired ⟨((loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0xA5A5A5A5A5A5A501#64).setPC
        0x1004#64, storeMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.addImm_inv))
    (by decide)

/-- `ADD WSP, WSP, #1` with SP = `0x00000001_00007ff0`: the 32-bit form reads bits 31:0 of
the stack pointer, `0x00007ff0`, adds 1, and writes the stack pointer with the result
zero-extended: SP = `0x00000000_00007ff1`. Bits 63:32 of SP, which were not zero, are
cleared. No X register changes. -/
theorem addImm_wsp_accepts :
    ExecRel (.addSubImm .w32 .add 31 31 1#12 false)
      ⟨loadCore 0x0000000100007ff0#64 0x1000#64, storeMemory⟩
      (.retired ⟨((loadCore 0x0000000100007ff0#64 0x1000#64).writeSP .w64 0x7ff1#64).setPC
        0x1004#64, storeMemory⟩) :=
  .addImm _ .w32 31 31 1#12 false

/-- The mistake: register 31 as the destination taken for the zero register, so that
`ADD SP, SP, #16` writes nothing and the stack pointer stays `0x7ff0`. The rule gives
SP = `0x8000`. -/
theorem addImm_sp_dest_rejects_zr :
    ¬ ExecRel (.addSubImm .w64 .add 31 31 16#12 false)
      ⟨loadCore 0x7ff0#64 0x1008#64, storeMemory⟩
      (.retired ⟨(loadCore 0x7ff0#64 0x1008#64).setPC 0x100c#64, storeMemory⟩) :=
  fun h => absurd (congrArg (·.core.sp) (Outcome.retired.inj h.addImm_inv)) (by decide)

/-- The mistake: the flags written, as ADDS would. For `ADD X0, SP, #16` with SP = `0x7ff0`
the sum `0x8000` is not negative, not zero, and has no carry and no overflow, so ADDS would
give N=0 Z=0 C=0 V=0. The rule keeps N=1 Z=0 C=1 V=0. The wrong outcome has the right X0
and PC. -/
theorem addImm_rejects_flags_written :
    ¬ ExecRel (.addSubImm .w64 .add 0 31 16#12 false)
      ⟨loadCore 0x7ff0#64 0x1004#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1004#64).writeX .w64 0 0x8000#64).setNZCV
        ⟨false, false, false, false⟩).setPC 0x1008#64, storeMemory⟩) :=
  fun h => absurd (congrArg (·.core.nzcv) (Outcome.retired.inj h.addImm_inv)) (by decide)

/-! ## LDR (immediate)

The memory is `storeMemory`. An accepting example is the rule with the value that the load
gives, written at the data size, and the fact that the load gives it, proved by the
recipe. -/

/-- LDR with an unsigned offset, when the value at the address is known: the only outcome
the rules allow is the one of the rule `ldrOffset` with that value. From
`ExecRel.ldr_offset_inv`: the rule for the failed load is excluded by its premise. The
rejecting example uses it. -/
theorem ldr_offset_only {m : MState} {o : Outcome} {w : Width} {rt rn : Reg}
    {imm12 : BitVec 12} {value : BitVec (8 * (w.bits / 8))}
    (loaded : load m.memory
      (m.core.readXSP .w64 rn + BitVec.ofNat 64 (w.bits / 8 * imm12.toNat)) (w.bits / 8) =
        some value)
    (h : ExecRel (.loadStoreImm (.ldr w) rt rn (.unsignedOffset imm12)) m o) :
    o = .retired ⟨(m.core.writeX w rt (BitVec.ofNat w.bits value.toNat)).setPC (m.core.pc + 4),
      m.memory⟩ := by
  rcases h.ldr_offset_inv with ⟨_, loaded', rfl⟩ | ⟨failed, _⟩
  · rw [Option.some.inj (loaded'.symm.trans loaded)]
  · exact nomatch failed.symm.trans loaded

/-- `LDR X1, [X0, #8]!` with X0 = `0x2000`: pre-index reads at `0x2000 + 8 = 0x2008`, the
bytes `99 aa bb cc dd ee ff 00`, so X1 = `0x00ffeedd_ccbbaa99`; then X0 becomes `0x2008`,
the address that was read. The PC moves from `0x1000` to `0x1004`. -/
theorem ldr_pre_accepts :
    ExecRel (.loadStoreImm (.ldr .w64) 1 0 (.preIndex 8#9))
      ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x2000#64, storeMemory⟩
      (.retired ⟨((((loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x00ffeeddccbbaa99#64).writeX .w64 0 0x2008#64).setPC 0x1004#64, storeMemory⟩) :=
  .ldrPre .w64 (value := 0x00ffeeddccbbaa99#64) 1 0 8#9 (by simp only [aarch64_image]; decide)

/-- `LDR W2, [X1, #-4]!`, the word `b85fcc22`, with X1 = `0x2008`: `imm9 = 0x1FC` is `-4`,
in bytes, so the four bytes are read at `0x2004`: `55 66 77 88`, the value `0x88776655`.
X2 = `0x00000000_88776655`, and X1 becomes `0x2004`. -/
theorem ldr_w_pre_negative_accepts :
    ExecRel (.loadStoreImm (.ldr .w32) 2 1 (.preIndex 0x1fc#9))
      ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 1 0x2008#64, storeMemory⟩
      (.retired ⟨((((loadCore 0x7ff0#64 0x1000#64).writeX .w64 1 0x2008#64).writeX .w64 2
        0x0000000088776655#64).writeX .w64 1 0x2004#64).setPC 0x1004#64, storeMemory⟩) :=
  .ldrPre .w32 (value := 0x88776655#32) 2 1 0x1fc#9 (by simp only [aarch64_image]; decide)

/-- `LDR X1, [X0, #8]!`, the word `f8408c01`, with X0 = `0x1ff8`: pre-index reads at the
base plus the offset, `0x1ff8 + 8 = 0x2000`, not at the base. The base `0x1ff8` lies in no
region of `storeMemory`, so a rule that read at the base would fault. X1 =
`0x88776655_44332211`, and X0 becomes `0x2000`. -/
theorem ldr_pre_base_unmapped_accepts :
    ExecRel (.loadStoreImm (.ldr .w64) 1 0 (.preIndex 8#9))
      ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x1ff8#64, storeMemory⟩
      (.retired ⟨((((loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x1ff8#64).writeX .w64 1
        0x8877665544332211#64).writeX .w64 0 0x2000#64).setPC 0x1004#64, storeMemory⟩) :=
  .ldrPre .w64 (value := 0x8877665544332211#64) 1 0 8#9 (by simp only [aarch64_image]; decide)

/-- `LDR X1, [X0, #16384]`, the word `f9600001`, with X0 = `0xFFFFFFFF_FFFFE000`:
`imm12 = 0x800` is the number 2048, not a negative one, so the offset is
`8 × 2048 = 0x4000`; the sum is on 64 bits and wraps to `0x2000`. X1 =
`0x88776655_44332211`. With `imm12` read as a signed number the address would be
`0xFFFFFFFF_FFFFA000`, in no region. -/
theorem ldr_offset_high_accepts :
    ExecRel (.loadStoreImm (.ldr .w64) 1 0 (.unsignedOffset 0x800#12))
      ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0xFFFFFFFFFFFFE000#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0xFFFFFFFFFFFFE000#64).writeX
        .w64 1 0x8877665544332211#64).setPC 0x1004#64, storeMemory⟩) :=
  .ldrOffset .w64 (value := 0x8877665544332211#64) 1 0 0x800#12
    (by simp only [aarch64_image]; decide)

/-- The rule `ldrPreFault`: `LDR W2, [X1, #-4]!`, the word `b85fcc22`, with X1 = `0x2000`.
The address `0x2000 - 4 = 0x1ffc` lies in no region. The outcome is `dataFault`. -/
theorem ldr_pre_fault_accepts :
    ExecRel (.loadStoreImm (.ldr .w32) 2 1 (.preIndex 0x1fc#9))
      ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 1 0x2000#64, storeMemory⟩ .dataFault :=
  .ldrPreFault .w32 2 1 0x1fc#9 (by simp only [aarch64_image]; decide)

/-- The rule `ldrPostFault`: `LDR X1, [X0], #8`, the word `f8408401`, with X0 = `0x3800`,
bytes that may be written and not read. Post-index reads at the base. The outcome is
`dataFault`. -/
theorem ldr_post_fault_accepts :
    ExecRel (.loadStoreImm (.ldr .w64) 1 0 (.postIndex 8#9))
      ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x3800#64, storeMemory⟩ .dataFault :=
  .ldrPostFault .w64 1 0 8#9 (by simp only [aarch64_image]; decide)

/-- `LDR X1, [X0]` with X0 = `0x200c`: the eight bytes run past the end of the region at
`0x2010`. The first four may be read; the other four lie in no region. The outcome is
`dataFault`. -/
theorem ldr_past_end_accepts :
    ExecRel (.loadStoreImm (.ldr .w64) 1 0 (.unsignedOffset 0#12))
      ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x200c#64, storeMemory⟩ .dataFault :=
  .ldrOffsetFault .w64 1 0 0#12 (by simp only [aarch64_image]; decide)

/-- `LDR W1, [X0]` at the same address `0x200c`: the four bytes `dd ee ff 00` are the last
of the region and load. X1 = `0x00000000_00ffeedd`. -/
theorem ldr_w_last_bytes_accepts :
    ExecRel (.loadStoreImm (.ldr .w32) 1 0 (.unsignedOffset 0#12))
      ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x200c#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x200c#64).writeX .w64 1
        0x0000000000ffeedd#64).setPC 0x1004#64, storeMemory⟩) :=
  .ldrOffset .w32 (value := 0x00ffeedd#32) 1 0 0#12 (by simp only [aarch64_image]; decide)

/-- `LDR X1, [X0]` with X0 = `0x3000`, the bytes that may be executed and not read:
`dataFault`. -/
theorem ldr_execute_only_accepts :
    ExecRel (.loadStoreImm (.ldr .w64) 1 0 (.unsignedOffset 0#12))
      ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x3000#64, storeMemory⟩ .dataFault :=
  .ldrOffsetFault .w64 1 0 0#12 (by simp only [aarch64_image]; decide)

/-- The mistake: the offset of a 64-bit LDR not scaled. `LDR X1, [X0, #8]` has `imm12 = 1`;
with X0 = `0x2000` an unscaled offset would read the eight bytes at `0x2001`,
`22 33 44 55 66 77 88 99`, and give X1 = `0x99887766_55443322`. The rule reads at `0x2008`
and gives `0x00ffeedd_ccbbaa99`. From `ldr_offset_only`: the value at `0x2008` is a fact
about the memory. -/
theorem ldr_scaled_rejects_unscaled :
    ¬ ExecRel (.loadStoreImm (.ldr .w64) 1 0 (.unsignedOffset 1#12))
      ⟨(loadCore 0x7ff0#64 0x1030#64).writeX .w64 0 0x2000#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1030#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x9988776655443322#64).setPC 0x1034#64, storeMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 1) (Outcome.retired.inj
    (ldr_offset_only (w := .w64) (value := 0x00ffeeddccbbaa99#64)
      (by simp only [aarch64_image]; decide) h))) (by decide)

/-! ## STR (immediate)

The memory before is `storeMemory`, and the memory of an accepted outcome is the image
with the stored bytes in front. An accepting example is the rule with the fact that
`store` gives that memory, `Image.store_memory_eq_some` of
`Silmaril.Machine.AArch64.Memory.Image.Thms`. -/

/-- `STR W2, [X1, #4]!`, the word `b8004c22`, with X1 = `0x2000` and X2 =
`0xA5A5A5A5_A5A5A502`: pre-index writes the four bytes of bits 31:0 of X2, `02 a5 a5 a5`,
at `0x2000 + 4 = 0x2004`, and X1 becomes `0x2004`. The PC moves from `0x1000` to `0x1004`.
-/
theorem str_w_pre_accepts :
    ExecRel (.loadStoreImm (.str .w32) 2 1 (.preIndex 4#9))
      ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 1 0x2000#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1000#64).writeX .w64 1 0x2000#64).writeX .w64 1
        0x2004#64).setPC 0x1004#64,
        Image.memory storeRegions ((0x2004, [0x02, 0xa5, 0xa5, 0xa5]) :: storeImage)⟩) :=
  .strPre .w32 2 1 4#9 (Image.store_memory_eq_some (by decide))

/-- `STR W2, [X1], #-4`, the word `b81fc422`, with X1 = `0x2004`: post-index writes at the
base itself, `0x2004`, the same bytes as the example before, and X1 becomes
`0x2004 - 4 = 0x2000`. The two forms write to the same address here and leave different
bases. -/
theorem str_w_post_accepts :
    ExecRel (.loadStoreImm (.str .w32) 2 1 (.postIndex 0x1fc#9))
      ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 1 0x2004#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1000#64).writeX .w64 1 0x2004#64).writeX .w64 1
        0x2000#64).setPC 0x1004#64,
        Image.memory storeRegions ((0x2004, [0x02, 0xa5, 0xa5, 0xa5]) :: storeImage)⟩) :=
  .strPost .w32 2 1 0x1fc#9 (Image.store_memory_eq_some (by decide))

/-- A failed store with pre-index: `STR X30, [SP, #-16]!` with SP = `0x7fe0`. The address
`0x7fe0 - 16 = 0x7fd0` lies in no region. The outcome is `dataFault`, which has no state. -/
theorem str_pre_unmapped_accepts :
    ExecRel (.loadStoreImm (.str .w64) 30 31 (.preIndex 0x1f0#9))
      ⟨loadCore 0x7fe0#64 0x1024#64, storeMemory⟩ .dataFault :=
  .strPreFault .w64 30 31 0x1f0#9 (by simp only [aarch64_image]; decide)

/-- The rule `strPostFault`: `STR W2, [X1], #-4`, the word `b81fc422`, with X1 = `0x2800`,
the region that may be read and not written. Post-index writes at the base. The outcome is
`dataFault`. -/
theorem str_post_fault_accepts :
    ExecRel (.loadStoreImm (.str .w32) 2 1 (.postIndex 0x1fc#9))
      ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 1 0x2800#64, storeMemory⟩ .dataFault :=
  .strPostFault .w32 2 1 0x1fc#9 (by simp only [aarch64_image]; decide)

/-- The mistake: that failed store retires, for example with the base written back. The
rules allow `dataFault` only (`ExecRel.eq_dataFault_of_accessFails`), so no outcome that
retires is allowed, with any next state. -/
theorem str_post_fault_rejects_retired (next : MState) :
    ¬ ExecRel (.loadStoreImm (.str .w32) 2 1 (.postIndex 0x1fc#9))
      ⟨(loadCore 0x7ff0#64 0x1000#64).writeX .w64 1 0x2800#64, storeMemory⟩ (.retired next) :=
  fun h => nomatch ExecRel.eq_dataFault_of_accessFails
    (by simp only [LoadStoreOp.AccessFails, Spec.accessAddress, aarch64_image]; decide) h

/-- The mistake: the stack pointer stored for register 31. `STR XZR, [X0]` with SP =
`0x7ff0` would then write `f0 7f 00 00 00 00 00 00` at `0x2000`. The rules store the zero
register: eight zero bytes. By `ExecRel.str_memory` the memory of a retired outcome is the
one `store` gives, which is the image with the stored bytes in front
(`Image.store_memory_eq_some_iff`). A load of the eight bytes at `0x2000` from that memory
gives 0, and from the wrong one `0x7ff0`. Two memories are not compared by `decide`; what
is read from them is. -/
theorem str_zr_rejects_sp_stored :
    ¬ ExecRel (.loadStoreImm (.str .w64) 31 0 (.unsignedOffset 0#12))
      ⟨(loadCore 0x7ff0#64 0x1020#64).writeX .w64 0 0x2000#64, storeMemory⟩
      (.retired ⟨((loadCore 0x7ff0#64 0x1020#64).writeX .w64 0 0x2000#64).setPC 0x1024#64,
        Image.memory storeRegions
          ((0x2000, [0xf0, 0x7f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]) :: storeImage)⟩) :=
  fun h => absurd (congrArg (load · 0x2000#64 8)
    (Image.store_memory_eq_some_iff.mp h.str_memory).2) (by simp only [aarch64_image]; decide)

/-! ## A whole step

The memory is `memory` of `Silmaril.Machine.AArch64.Step.Examples.Defs`. The facts about it
are those of `Silmaril.Machine.AArch64.Step.Examples.Thms`. -/

/-- PC = `0x1002`, inside the code and not a multiple of 4: the fetch fails, and the rule
`fetchFails` gives `fetchFault`. The four bytes from `0x1002` are mapped and may be
executed, so the cause is the alignment alone. -/
theorem step_accepts_misaligned : Step ⟨core0.setPC 0x1002#64, memory⟩ .fetchFault :=
  .fetchFails (fetch_eq_none_of_misaligned (by decide))

/-- PC = `0x2000`: aligned, in a region that may be read and written, at bytes that are a
RET. The region may not be executed, so the fetch fails, and the rule `fetchFails` gives
`fetchFault`. -/
theorem step_accepts_not_executable : Step ⟨core0.setPC 0x2000#64, memory⟩ .fetchFault :=
  .fetchFails (fetch_eq_none_of_not_executable (by decide))

/-- PC = `0x100C`: the word `00000000` is fetched, and `decode` gives `none` for it. The
rule `decodeRejects` gives `unsupported` with that word. -/
theorem step_accepts_undecoded :
    Step ⟨core0.setPC 0x100C#64, memory⟩ (.unsupported 0x00000000#32) :=
  .decodeRejects fetch_100C (by decide)

/-- PC = `0xFFFFFFFFFFFFFFFC`, the last instruction address: the word fetched there is a
RET, which does decode. The rule `lastAddress` gives `unsupported` with that word; it does
not ask whether the word decodes. -/
theorem step_accepts_last_address :
    Step ⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, memory⟩ (.unsupported 0xd65f03c0#32) :=
  .lastAddress fetch_last rfl

/-- The first step of the saturating addition. The word at `0x1000` is `0x2b010000`, it
decodes to `ADDS W0, W0, W1`, and `0x1000` is not the last instruction address. So the rule
`executes` gives what `ExecRel` allows for that instruction in `core0`, which is
`adds_accepts`: W0 = 0, the flags N=0 Z=1 C=1 V=0, and the PC at `0x1004`. -/
theorem step_accepts_adds : Step ⟨core0, memory⟩ (.retired ⟨core1, memory⟩) :=
  .executes fetch_1000 decode_2b010000 (by decide) adds_accepts nofun

/-- The second step. The word at `0x1004` is `0x5a9f3000`, `CSINV W0, W0, WZR, CC`. The
rule `executes` gives what `ExecRel` allows for it in `core1`, which is
`csinv_else_accepts`: W0 = `0xFFFFFFFF` and the PC at `0x1008`. -/
theorem step_accepts_csinv : Step ⟨core1, memory⟩ (.retired ⟨core2, memory⟩) :=
  .executes fetch_1004 decode_5a9f3000 (by decide) csinv_else_accepts nofun

/-- The third step. The word at `0x1008` is `0xd65f03c0`, `RET`. The rule `executes` gives
what `ExecRel` allows for it in `core2`, which is `ret_accepts`: the PC becomes X30 =
`0x4000`, and nothing else changes. -/
theorem step_accepts_ret : Step ⟨core2, memory⟩ (.retired ⟨core2.setPC 0x4000#64, memory⟩) :=
  .executes fetch_1008 decode_d65f03c0 (by decide) ret_accepts nofun

/-- The mistake: the alignment check left out. The four bytes from `0x1002` are mapped and
may be executed: `01 2b 00 30`, the word `0x30002b01`, which `decode` does not decode. A
model without the check would end in `unsupported` with that word. At a misaligned PC the
fetch fails, and the rules then allow `fetchFault` only. So `unsupported` is not allowed
there, with any word. -/
theorem step_rejects_unsupported_misaligned (word : BitVec 32) :
    ¬ Step ⟨core0.setPC 0x1002#64, memory⟩ (.unsupported word) :=
  fun h => Outcome.noConfusion
    (Step.eq_fetchFault_of_fetch_none (fetch_eq_none_of_misaligned (by decide)) h)

/-- The mistake: the guard at the last instruction address left out. The word there is a
RET, and a model without the guard would execute it and retire. At `lastInstrAddress` the
rules allow `unsupported` only. So no outcome that retires is allowed there, with any next
state. -/
theorem step_rejects_retired_last_address (next : MState) :
    ¬ Step ⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, memory⟩ (.retired next) :=
  fun h => Outcome.noConfusion (Step.eq_unsupported_of_last_address fetch_last rfl h)

/-- The mistake: `unsupported` with a word that was not fetched. The word at `0x100C` is
`00000000`. `0xd65f03c0` is the RET in the four bytes before it, at `0x1008`. The rules
allow `unsupported` with the fetched word only. -/
theorem step_rejects_other_word :
    ¬ Step ⟨core0.setPC 0x100C#64, memory⟩ (.unsupported 0xd65f03c0#32) :=
  fun h => absurd
    (Outcome.unsupported.inj (Step.eq_unsupported_of_decode_none fetch_100C (by decide) h))
    (by decide)

/-- The mistake: a fault where an instruction is executed. At `0x1000` a word is fetched,
and it decodes to ADDS. So the outcome is one that `ExecRel` allows for ADDS, and that is
the outcome of the rule `adds`, which ends in `retired`. `fetchFault` is not allowed. -/
theorem step_rejects_fetchFault_adds : ¬ Step ⟨core0, memory⟩ .fetchFault :=
  fun h => Outcome.noConfusion
    (Step.execRel_of_fetch_decode fetch_1000 decode_2b010000 (by decide) nofun h).adds_inv

/-- The mistake: an instruction executed that is not the one at the PC. The state is at
`0x1000`, where the word is ADDS. The wrong outcome is what the RET at `0x1008` would give
in this state: the PC at X30 = `0x4000`, and nothing else changed. The rules give the
outcome of ADDS, with the PC at `0x1004`. -/
theorem step_rejects_ret_at_adds :
    ¬ Step ⟨core0, memory⟩ (.retired ⟨core0.setPC 0x4000#64, memory⟩) :=
  fun h => absurd (congrArg (·.core.pc) (Outcome.retired.inj
    (Step.execRel_of_retired fetch_1000 decode_2b010000 h).adds_inv)) (by decide)

/-- Whatever state a step from `core0` retires with, bits 63:32 of X0 are zero in it. The
word at `0x1000` is the 32-bit `ADDS W0, W0, W1`, and X0 held `0xDEADBEEF_FFFFFFFF` before.
This is `Step.addSub_w32_high` on the fixture word. -/
theorem step_adds_clears_upper {next : MState} (h : Step ⟨core0, memory⟩ (.retired next)) :
    (next.core.readX .w64 0#5).extractLsb' 32 32 = 0#32 :=
  Step.addSub_w32_high fetch_1000 decode_2b010000 h

/-- Whatever state a step from `second0` retires with, the registers, the stack pointer and
the memory are those before the step. The word at `0x5000` is `CMP W0, W1`, a SUBS with
register 31 as the destination. The flags and the PC are not in the statement: they do
change (`cmp_accepts`). This is `Step.addSub_zr_dest` on the fixture word. -/
theorem step_cmp_writes_nothing {next : MState} (h : Step ⟨second0, memory⟩ (.retired next)) :
    next.core.regs = second0.regs ∧ next.core.sp = second0.sp ∧ next.memory = memory :=
  Step.addSub_zr_dest fetch_5000 decode_6b01001f h

/-- Whatever state a step from `core1` retires with, W0 is `0xFFFFFFFF` in it. The word at
`0x1004` is `CSINV W0, W0, WZR, CC`, and CC does not hold in `core1`, where C = 1. NOT of
the zero register at 32 bits is all ones. This is `Step.csinv_zr_else` on the fixture
word. -/
theorem step_csinv_all_ones {next : MState} (h : Step ⟨core1, memory⟩ (.retired next)) :
    next.core.readX .w32 0#5 = 0xFFFFFFFF#32 :=
  Step.csinv_zr_else fetch_1004 decode_5a9f3000 (by decide) (by decide) h

/-! ### The compare, and the only outcome of the ADDS -/

/-- The first step of the second run. The word at `0x5000` is `0x6b01001f`, `CMP W0, W1`.
The rule `executes` gives what `ExecRel` allows for it in `second0`, which is
`cmp_accepts`: the flags N=1 Z=0 C=1 V=0, the PC at `0x5004`, and no register changed. So
`step_cmp_writes_nothing` below is about a step that does retire. -/
theorem step_accepts_cmp : Step ⟨second0, memory⟩ (.retired ⟨second1, memory⟩) :=
  .executes fetch_5000 decode_6b01001f (by decide) cmp_accepts nofun

/-- Every outcome the rules allow for a step from `core0` is the one of
`step_accepts_adds`. This excludes an outcome that is wrong in any part: a register, a
flag, the PC, the memory, or the kind of outcome. -/
theorem step_adds_only {o : Outcome} (h : Step ⟨core0, memory⟩ o) :
    o = .retired ⟨core1, memory⟩ :=
  (Step.execRel_of_fetch_decode fetch_1000 decode_2b010000 (by decide) nofun h).adds_inv

/-- The mistake: `decodeRejects` without its premise that the word does not decode. The
word at `0x1000` is `0x2b010000`, and it does decode, to ADDS. So `unsupported` with that
word is not allowed there. -/
theorem step_rejects_unsupported_adds :
    ¬ Step ⟨core0, memory⟩ (.unsupported 0x2b010000#32) :=
  fun h => Outcome.noConfusion
    (Step.execRel_of_fetch_decode fetch_1000 decode_2b010000 (by decide) nofun h).adds_inv

/-- The mistake: `lastAddress` without its premise that the word was fetched. At the last
instruction address the word is the RET `0xd65f03c0`; `unsupported` with another word,
here `00000000`, is not allowed. -/
theorem step_rejects_other_word_last_address :
    ¬ Step ⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, memory⟩ (.unsupported 0x00000000#32) :=
  fun h => absurd
    (Outcome.unsupported.inj (Step.eq_unsupported_of_last_address fetch_last rfl h))
    (by decide)

/-! ### A word that does not decode and is not zero -/

/-- The word at `0x1000` of `rejectedWordMemory` is `0xd65f03c1`. -/
theorem fetch_rejectedWord : fetch rejectedWordMemory 0x1000#64 = some 0xd65f03c1#32 := by
  simp only [aarch64_image]
  decide

/-- Every mapped byte of `rejectedWordMemory` has a value. -/
theorem rejectedWordMemory_wellFormed : rejectedWordMemory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- PC = `0x1000` in `rejectedWordMemory`: the word `0xd65f03c1` is fetched and `decode`
gives `none` for it. The rule `decodeRejects` gives `unsupported` with that word. In
`step_accepts_undecoded` the word is `00000000`; here it is not zero. -/
theorem step_accepts_undecoded_nonzero :
    Step ⟨core0, rejectedWordMemory⟩ (.unsupported 0xd65f03c1#32) :=
  .decodeRejects fetch_rejectedWord decode_d65f03c1

/-- The mistake: `unsupported` with a fixed word in the place of the fetched one. The word
fetched is `0xd65f03c1`, so `unsupported` with `00000000` is not allowed. -/
theorem step_rejects_zero_word :
    ¬ Step ⟨core0, rejectedWordMemory⟩ (.unsupported 0x00000000#32) :=
  fun h => absurd (Outcome.unsupported.inj
    (Step.eq_unsupported_of_decode_none fetch_rejectedWord decode_d65f03c1 h)) (by decide)

/-! ### An instruction that does not branch, at the last instruction address -/

/-- The word at the last instruction address of `lastAddsMemory` is `0x2b010000`. -/
theorem fetch_lastAdds :
    fetch lastAddsMemory 0xFFFFFFFFFFFFFFFC#64 = some 0x2b010000#32 := by
  simp only [aarch64_image]
  decide

/-- Every mapped byte of `lastAddsMemory` has a value. -/
theorem lastAddsMemory_wellFormed : lastAddsMemory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- PC = `0xFFFFFFFFFFFFFFFC` in `lastAddsMemory`: the word there is ADDS, which does not
branch. After it `PC + 4` would pass the top of the address space, where Arm's PC "becomes
UNKNOWN" (Arm ARM D7.2.1, p. D7-7640). The rule `lastAddress` gives `unsupported` with the
word. This is the case the guard is for; `step_accepts_last_address` has a RET there. -/
theorem step_accepts_adds_last_address :
    Step ⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, lastAddsMemory⟩ (.unsupported 0x2b010000#32) :=
  .lastAddress fetch_lastAdds rfl

/-- The mistake: the guard at the last instruction address for RET only. The ADDS there
must not retire, with any next state; a model that executed it would retire with PC 0. -/
theorem step_rejects_retired_adds_last_address (next : MState) :
    ¬ Step ⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, lastAddsMemory⟩ (.retired next) :=
  fun h => Outcome.noConfusion (Step.eq_unsupported_of_last_address fetch_lastAdds rfl h)

/-! ### A failed fetch at the last instruction address -/

/-- In `emptyMemory` the fetch at the last instruction address fails: no region is there. -/
theorem fetch_empty_last : fetch emptyMemory 0xFFFFFFFFFFFFFFFC#64 = none := by
  simp only [aarch64_image]
  decide

/-- PC = `0xFFFFFFFFFFFFFFFC` in `emptyMemory`: the fetch fails, and the rule `fetchFails`
gives `fetchFault`. The last instruction address changes nothing about a failed fetch. -/
theorem step_accepts_unmapped_last_address :
    Step ⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, emptyMemory⟩ .fetchFault :=
  .fetchFails fetch_empty_last

/-- The mistake: the guard at the last instruction address tested before the fetch. No
word is fetched there in `emptyMemory`, so `unsupported` is not allowed, with any word. -/
theorem step_rejects_unsupported_unmapped_last_address (word : BitVec 32) :
    ¬ Step ⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, emptyMemory⟩ (.unsupported word) :=
  fun h => Outcome.noConfusion (Step.eq_fetchFault_of_fetch_none fetch_empty_last h)

/-! ### B.cond and ORR

The memory is `branchMemory` of `Silmaril.Machine.AArch64.Rel.Examples.Defs`: the word
`5400008b`, `B.LT` with `imm19 = 4`, at `0x1004`, and the word `2a0103e0`, `MOV W0, W1`, at
`0x1014`. -/

/-- The bytes `8b 00 00 54` at `0x1004` of `branchMemory` are the word `0x5400008b`. -/
theorem fetch_branch_1004 : fetch branchMemory 0x1004#64 = some 0x5400008b#32 := by
  simp only [aarch64_image]
  decide

/-- The bytes `e0 03 01 2a` at `0x1014` of `branchMemory` are the word `0x2a0103e0`. -/
theorem fetch_branch_1014 : fetch branchMemory 0x1014#64 = some 0x2a0103e0#32 := by
  simp only [aarch64_image]
  decide

/-- Every mapped byte of `branchMemory` has a value. -/
theorem branchMemory_wellFormed : branchMemory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- A step at the `B.LT` with N = 1 and V = 0. The word at `0x1004` is `0x5400008b`, it
decodes to `B.LT` with `imm19 = 4`, and `0x1004` is not the last instruction address. So
the rule `executes` gives what `ExecRel` allows for it, which is `blt_taken_accepts`: the
PC at `0x1014`, where the `MOV W0, W1` is. -/
theorem step_accepts_blt_taken :
    Step ⟨branch0 ⟨true, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x1014#64, branchMemory⟩) :=
  .executes fetch_branch_1004 decode_5400008b (by decide) blt_taken_accepts nofun

/-- A step at the same word with N = 0 and V = 0: the branch is not taken
(`blt_not_taken_accepts`), and the PC is at `0x1008`. -/
theorem step_accepts_blt_not_taken :
    Step ⟨branch0 ⟨false, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, false, false, false⟩).setPC 0x1008#64, branchMemory⟩) :=
  .executes fetch_branch_1004 decode_5400008b (by decide) blt_not_taken_accepts nofun

/-- A step at the `MOV W0, W1` in `orr0`. The word at `0x1014` is `0x2a0103e0`, and it
decodes to ORR with register 31 as the first operand. The rule `executes` gives what
`ExecRel` allows for it, which is `mov_w_accepts`: X0 = `0x00000000_00FF00FF` and the PC at
`0x1018`. -/
theorem step_accepts_mov :
    Step ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 0 0x0000000000FF00FF#64).setPC 0x1018#64, branchMemory⟩) :=
  .executes fetch_branch_1014 decode_2a0103e0 (by decide) mov_w_accepts nofun

/-- The mistake: a branch that is never taken, for a whole step. With N = 1 and V = 0 the
step at `0x1004` must not go on to `0x1008` (`blt_taken_rejects_fallthrough`). -/
theorem step_rejects_blt_fallthrough :
    ¬ Step ⟨branch0 ⟨true, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x1008#64, branchMemory⟩) :=
  fun h => blt_taken_rejects_fallthrough
    (Step.execRel_of_retired fetch_branch_1004 decode_5400008b h)

/-- The mistake: a branch that is always taken, for a whole step. With N = 0 and V = 0 the
step at `0x1004` must not go to `0x1014` (`blt_not_taken_rejects_target`). -/
theorem step_rejects_blt_target :
    ¬ Step ⟨branch0 ⟨false, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, false, false, false⟩).setPC 0x1014#64, branchMemory⟩) :=
  fun h => blt_not_taken_rejects_target
    (Step.execRel_of_retired fetch_branch_1004 decode_5400008b h)

/-- The mistake: the word `0x5400008b` taken for one that the model does not decode. It
does decode, to B.cond, and both rules for B.cond end in `retired`. So `unsupported` with
that word is not allowed, whatever the flags. -/
theorem step_rejects_unsupported_blt (flags : NZCV) :
    ¬ Step ⟨branch0 flags, branchMemory⟩ (.unsupported 0x5400008b#32) :=
  fun h => (Step.execRel_of_fetch_decode fetch_branch_1004 decode_5400008b
    (show (0x1004#64 : BitVec 64) ≠ lastInstrAddress by decide) nofun h).bCond_inv.elim
    (fun e => Outcome.noConfusion e.2) (fun e => Outcome.noConfusion e.2)

/-- The mistake: register 31 read as the stack pointer, for a whole step. The step at the
`MOV W0, W1` must not give X0 = `0x00FF80FF` (`mov_w_rejects_sp`). -/
theorem step_rejects_mov_sp :
    ¬ Step ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 0 0x0000000000FF80FF#64).setPC 0x1018#64, branchMemory⟩) :=
  fun h => mov_w_rejects_sp (Step.execRel_of_retired fetch_branch_1014 decode_2a0103e0 h)

/-- Whatever state a step at the `B.LT` retires with, and whatever the flags, it is the
state before with the PC set, and the memory is the same: no register, no flag and no byte
is written. This is `Step.bCond_pc_only` on the fixture word. -/
theorem step_blt_pc_only (flags : NZCV) {next : MState}
    (h : Step ⟨branch0 flags, branchMemory⟩ (.retired next)) :
    next.core = (branch0 flags).setPC next.core.pc ∧ next.memory = branchMemory :=
  Step.bCond_pc_only fetch_branch_1004 decode_5400008b h

/-- Whatever state a step from `orr0` retires with, bits 63:32 of X0 are zero in it. The
word at `0x1014` is the 32-bit `MOV W0, W1`, and X0 held `0xDEADBEEF_FFFFFFFF` before. This
is `Step.logicalShifted_w32_high` on the fixture word. -/
theorem step_mov_clears_upper {next : MState} (h : Step ⟨orr0, branchMemory⟩ (.retired next)) :
    (next.core.readX .w64 0#5).extractLsb' 32 32 = 0#32 :=
  Step.logicalShifted_w32_high fetch_branch_1014 decode_2a0103e0 h

/-! ### LDRB, CBZ, CBNZ, MOVZ and NOP

The memory is `loadMemory` of `Silmaril.Machine.AArch64.Step.Examples.Defs`, and the facts
about its words are `fetch_load_1000` to `fetch_load_1030` of
`Silmaril.Machine.AArch64.Step.Examples.Thms`. An example `step_accepts_…` here has the
state and the outcome of the example `step_…` of the same name there, where `MState.step`
gives it; here it is derived from the rules. -/

/-- A step at `LDRB W1, [X0]` with X0 = `0x2001`. The rule `executes` gives what `ExecRel`
allows for the load, which is the rule `ldrbOffset` with the byte `ff` at `0x2001`: X1 =
`0x00000000_000000FF` and the PC at `0x1004`. The base register is not 31, so the premise
about the stack pointer holds with no proof. -/
theorem step_accepts_ldrb_offset :
    Step ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0xFF#64).setPC 0x1004#64, loadMemory⟩) :=
  .executes fetch_load_1000 decode_39400001 (by decide)
    (.ldrbOffset (byte := 0xFF#8) 1 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- Every outcome the rules allow for that step is the one of `step_accepts_ldrb_offset`.
The three rejecting examples after it each name one way to get it wrong. -/
theorem step_ldrb_offset_only {o : Outcome}
    (h : Step ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64, loadMemory⟩ o) :
    o = .retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64).writeX .w64 1
      0xFF#64).setPC 0x1004#64, loadMemory⟩ :=
  ldrb_offset_only (byte := 0xFF#8) (by simp only [aarch64_image]; decide)
    (Step.execRel_of_fetch_decode fetch_load_1000 decode_39400001 (by decide) nofun h)

/-- The mistake: the byte sign-extended. The byte `ff` has its top bit set; extended with
ones X1 would be `0xFFFFFFFF_FFFFFFFF`. The rules give `0x00000000_000000FF`. -/
theorem step_ldrb_offset_rejects_sign_extended :
    ¬ Step ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0xFFFFFFFFFFFFFFFF#64).setPC 0x1004#64, loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 1)
    (Outcome.retired.inj (step_ldrb_offset_only h))) (by decide)

/-- The mistake: only the low byte of the register written. X1 held
`0xA5A5A5A5_A5A5A501`; with bits 63:8 kept it would be `0xA5A5A5A5_A5A5A5FF`. The rules
give `0x00000000_000000FF`: the write is a 32-bit write of the zero-extended byte. -/
theorem step_ldrb_offset_rejects_upper_kept :
    ¬ Step ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0xA5A5A5A5A5A5A5FF#64).setPC 0x1004#64, loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 1)
    (Outcome.retired.inj (step_ldrb_offset_only h))) (by decide)

/-- The mistake: the PC not advanced. The wrong outcome has the right registers and the PC
still at `0x1000`. The rules give `0x1004`. -/
theorem step_ldrb_offset_rejects_pc_not_advanced :
    ¬ Step ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0xFF#64).setPC 0x1000#64, loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.pc)
    (Outcome.retired.inj (step_ldrb_offset_only h))) (by decide)

/-- A step at `LDRB W2, [X1, #1]!` with X1 = `0x2000`: the rule `ldrbPre` with the byte
`ff` at `0x2001`. X2 = `0xFF`, X1 = `0x2001`, and the PC at `0x1008`. -/
theorem step_accepts_ldrb_pre :
    Step ⟨(loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x2000#64, loadMemory⟩
      (.retired ⟨((((loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x2000#64).writeX .w64 2
        0xFF#64).writeX .w64 1 0x2001#64).setPC 0x1008#64, loadMemory⟩) :=
  .executes fetch_load_1004 decode_38401c22 (by decide)
    (.ldrbPre (byte := 0xFF#8) 2 1 1#9 (by simp only [aarch64_image]; decide)) nofun

/-- Every outcome the rules allow for that step is the one of `step_accepts_ldrb_pre`. -/
theorem step_ldrb_pre_only {o : Outcome}
    (h : Step ⟨(loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x2000#64, loadMemory⟩ o) :
    o = .retired ⟨((((loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x2000#64).writeX .w64 2
      0xFF#64).writeX .w64 1 0x2001#64).setPC 0x1008#64, loadMemory⟩ :=
  ldrb_pre_only (byte := 0xFF#8) (by simp only [aarch64_image]; decide)
    (Step.execRel_of_fetch_decode fetch_load_1004 decode_38401c22 (by decide) nofun h)

/-- The mistake: pre-index read as post-index. The byte at the base `0x2000` is `68`; a
load from there would give X2 = `0x68`. The rules read `0x2001` and give `0xFF`. -/
theorem step_ldrb_pre_rejects_post_byte :
    ¬ Step ⟨(loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x2000#64, loadMemory⟩
      (.retired ⟨((((loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x2000#64).writeX .w64 2
        0x68#64).writeX .w64 1 0x2001#64).setPC 0x1008#64, loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 2)
    (Outcome.retired.inj (step_ldrb_pre_only h))) (by decide)

/-- The mistake: the writeback left out. The wrong outcome has the right X2 and X1 still
`0x2000`. The rules give X1 = `0x2001`. -/
theorem step_ldrb_pre_rejects_no_writeback :
    ¬ Step ⟨(loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x2000#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x2000#64).writeX .w64 2
        0xFF#64).setPC 0x1008#64, loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 1)
    (Outcome.retired.inj (step_ldrb_pre_only h))) (by decide)

/-- A step at `LDRB W2, [X1], #1` with X1 = `0x2000`: the rule `ldrbPost` with the byte
`68` at `0x2000`. X2 = `0x68`, X1 = `0x2001`, and the PC at `0x100c`. -/
theorem step_accepts_ldrb_post :
    Step ⟨(loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x2000#64, loadMemory⟩
      (.retired ⟨((((loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x2000#64).writeX .w64 2
        0x68#64).writeX .w64 1 0x2001#64).setPC 0x100c#64, loadMemory⟩) :=
  .executes fetch_load_1008 decode_38401422 (by decide)
    (.ldrbPost (byte := 0x68#8) 2 1 1#9 (by simp only [aarch64_image]; decide)) nofun

/-- Every outcome the rules allow for that step is the one of `step_accepts_ldrb_post`. -/
theorem step_ldrb_post_only {o : Outcome}
    (h : Step ⟨(loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x2000#64, loadMemory⟩ o) :
    o = .retired ⟨((((loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x2000#64).writeX .w64 2
      0x68#64).writeX .w64 1 0x2001#64).setPC 0x100c#64, loadMemory⟩ :=
  ldrb_post_only (byte := 0x68#8) (by simp only [aarch64_image]; decide)
    (Step.execRel_of_fetch_decode fetch_load_1008 decode_38401422 (by decide) nofun h)

/-- The mistake: post-index read as pre-index. The byte at `0x2000 + 1` is `ff`; a load
from there would give X2 = `0xFF`. The rules read the base `0x2000` and give `0x68`. -/
theorem step_ldrb_post_rejects_pre_byte :
    ¬ Step ⟨(loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x2000#64, loadMemory⟩
      (.retired ⟨((((loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x2000#64).writeX .w64 2
        0xFF#64).writeX .w64 1 0x2001#64).setPC 0x100c#64, loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 2)
    (Outcome.retired.inj (step_ldrb_post_only h))) (by decide)

/-- The mistake: the writeback left out. The wrong outcome has the right X2 and X1 still
`0x2000`. The rules give X1 = `0x2001`. -/
theorem step_ldrb_post_rejects_no_writeback :
    ¬ Step ⟨(loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x2000#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x2000#64).writeX .w64 2
        0x68#64).setPC 0x100c#64, loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 1)
    (Outcome.retired.inj (step_ldrb_post_only h))) (by decide)

/-- A step at `LDRB W0, [SP]` with SP = `0x8000`. The instruction is a load with register
31 as its base, so the rule `executes` asks that the stack pointer is a multiple of 16,
and `0x8000` is. The rule `ldrbOffset` reads the byte `3c` at `0x8000`: X0 = `0x3C` and
the PC at `0x1010`. -/
theorem step_accepts_ldrb_sp :
    Step ⟨loadCore 0x8000#64 0x100c#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x100c#64).writeX .w64 0 0x3C#64).setPC 0x1010#64,
        loadMemory⟩) :=
  .executes fetch_load_100c decode_394003e0 (by decide)
    (.ldrbOffset (byte := 0x3C#8) 0 31 0#12 (by simp only [aarch64_image]; decide))
    (fun _ => by decide)

/-- The mistake: register 31 as the base read as the zero register. The address would be
0, where nothing is mapped, and the load would fail. The rules read at the stack pointer,
`0x8000`, where the byte is `3c`, so `dataFault` is not allowed. -/
theorem step_ldrb_sp_rejects_dataFault :
    ¬ Step ⟨loadCore 0x8000#64 0x100c#64, loadMemory⟩ .dataFault :=
  fun h => Outcome.noConfusion
    (ldrb_offset_only (byte := 0x3C#8) (by simp only [aarch64_image]; decide)
      (Step.execRel_of_fetch_decode fetch_load_100c decode_394003e0 (by decide) (by decide) h))

/-- A step at the same word with SP = `0x7ff8`: `0x7ff8` is 8 modulo 16, so the rule
`spMisaligned` gives `unsupported` with the word. The byte at `0x7ff8` is readable (`c3`),
so the cause is the alignment alone. -/
theorem step_accepts_ldrb_sp_misaligned :
    Step ⟨loadCore 0x7ff8#64 0x100c#64, loadMemory⟩ (.unsupported 0x394003e0#32) :=
  .spMisaligned fetch_load_100c decode_394003e0 rfl (by decide)

/-- The mistake: the guard for the stack pointer left out. A model without it would read
the byte `c3` at `0x7ff8` and retire. With a misaligned stack pointer the rules allow
`unsupported` only. So no outcome that retires is allowed, with any next state. -/
theorem step_ldrb_sp_misaligned_rejects_retired (next : MState) :
    ¬ Step ⟨loadCore 0x7ff8#64 0x100c#64, loadMemory⟩ (.retired next) :=
  fun h => Outcome.noConfusion
    (Step.eq_unsupported_of_sp_misaligned fetch_load_100c decode_394003e0 rfl (by decide) h)

/-- The mistake: a misaligned stack pointer taken for a failed load. `dataFault` is not
allowed there either. -/
theorem step_ldrb_sp_misaligned_rejects_dataFault :
    ¬ Step ⟨loadCore 0x7ff8#64 0x100c#64, loadMemory⟩ .dataFault :=
  fun h => Outcome.noConfusion
    (Step.eq_unsupported_of_sp_misaligned fetch_load_100c decode_394003e0 rfl (by decide) h)

/-- A step at `LDRB W0, [SP], #1` with SP = `0x8000`: the rule `ldrbPost` with the byte
`3c` at `0x8000`. X0 = `0x3C`, the stack pointer becomes `0x8001`, and the PC is at
`0x1014`. The stack pointer after the step is misaligned; the guard is about the stack
pointer before it. -/
theorem step_accepts_ldrb_sp_post :
    Step ⟨loadCore 0x8000#64 0x1010#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x8000#64 0x1010#64).writeX .w64 0 0x3C#64).writeSP .w64
        0x8001#64).setPC 0x1014#64, loadMemory⟩) :=
  .executes fetch_load_1010 decode_384017e0 (by decide)
    (.ldrbPost (byte := 0x3C#8) 0 31 1#9 (by simp only [aarch64_image]; decide))
    (fun _ => by decide)

/-- Every outcome the rules allow for that step is the one of
`step_accepts_ldrb_sp_post`. -/
theorem step_ldrb_sp_post_only {o : Outcome}
    (h : Step ⟨loadCore 0x8000#64 0x1010#64, loadMemory⟩ o) :
    o = .retired ⟨(((loadCore 0x8000#64 0x1010#64).writeX .w64 0 0x3C#64).writeSP .w64
      0x8001#64).setPC 0x1014#64, loadMemory⟩ :=
  ldrb_post_only (byte := 0x3C#8) (by simp only [aarch64_image]; decide)
    (Step.execRel_of_fetch_decode fetch_load_1010 decode_384017e0 (by decide)
      (fun _ => by decide) h)

/-- The mistake: the writeback done through `X{}`, which ignores a write to register 31.
The stack pointer would still be `0x8000`. The rules give `0x8001`. -/
theorem step_ldrb_sp_post_rejects_sp_kept :
    ¬ Step ⟨loadCore 0x8000#64 0x1010#64, loadMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1010#64).writeX .w64 0 0x3C#64).setPC 0x1014#64,
        loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.sp)
    (Outcome.retired.inj (step_ldrb_sp_post_only h))) (by decide)

/-- In the state after that step, every register but X0 holds what it held before: the
writeback to register 31 went to the stack pointer and to no X register. Read back from
the expected state, for all of the registers 1 to 30 and for register 31 read as the zero
register. -/
theorem ldrb_sp_post_other_registers (r : Reg) (other : r ≠ 0#5) :
    ((((loadCore 0x8000#64 0x1010#64).writeX .w64 0 0x3C#64).writeSP .w64 0x8001#64).setPC
      0x1014#64).readX .w64 r = (loadCore 0x8000#64 0x1010#64).readX .w64 r := by
  revert r
  decide

/-- A step at `LDRB W0, [SP]` with SP = `0x8001`, the value that step leaves: the rule
`spMisaligned` gives `unsupported` with the word. -/
theorem step_accepts_ldrb_sp_after_post :
    Step ⟨loadCore 0x8001#64 0x100c#64, loadMemory⟩ (.unsupported 0x394003e0#32) :=
  .spMisaligned fetch_load_100c decode_394003e0 rfl (by decide)

/-- A step at `LDRB W0, [SP, #2048]` with SP = `0x8000`: the stack pointer is a multiple
of 16, and the address `0x8800` lies in no region. The rule `executes` gives what
`ExecRel` allows, which is the rule `ldrbOffsetFault`: `dataFault`. -/
theorem step_accepts_ldrb_sp_unmapped :
    Step ⟨loadCore 0x8000#64 0x1014#64, loadMemory⟩ .dataFault :=
  .executes fetch_load_1014 decode_396003e0 (by decide)
    (.ldrbOffsetFault 0 31 0x800#12 (by simp only [aarch64_image]; decide))
    (fun _ => by decide)

/-- The mistake: a failed load taken for "no claim". With the stack pointer aligned the
load is executed, and no rule of `ExecRel` gives `unsupported`. So `unsupported` is not
allowed there, with any word. -/
theorem step_ldrb_sp_unmapped_rejects_unsupported (word : BitVec 32) :
    ¬ Step ⟨loadCore 0x8000#64 0x1014#64, loadMemory⟩ (.unsupported word) :=
  fun h => (Step.execRel_of_fetch_decode fetch_load_1014 decode_396003e0 (by decide)
    (fun _ => by decide) h).ne_unsupported word rfl

/-- A step at the same word with SP = `0x7ff8`: the stack pointer is misaligned and the
address `0x87f8` lies in no region. The rule `spMisaligned` gives `unsupported` with the
word; it has no premise about the load. -/
theorem step_accepts_ldrb_sp_misaligned_unmapped :
    Step ⟨loadCore 0x7ff8#64 0x1014#64, loadMemory⟩ (.unsupported 0x396003e0#32) :=
  .spMisaligned fetch_load_1014 decode_396003e0 rfl (by decide)

/-- The mistake: the read done before the SP alignment check. The load at `0x87f8` would
fail and the outcome would be `dataFault`. The check comes first (priority 42 before
priority 45 in R_ZFGJP, Arm ARM D1.4.5.6, p. D1-7236), so `dataFault` is not allowed. -/
theorem step_ldrb_sp_misaligned_unmapped_rejects_dataFault :
    ¬ Step ⟨loadCore 0x7ff8#64 0x1014#64, loadMemory⟩ .dataFault :=
  fun h => Outcome.noConfusion
    (Step.eq_unsupported_of_sp_misaligned fetch_load_1014 decode_396003e0 rfl (by decide) h)

/-- No outcome that retires is allowed there either, with any next state. -/
theorem step_ldrb_sp_misaligned_unmapped_rejects_retired (next : MState) :
    ¬ Step ⟨loadCore 0x7ff8#64 0x1014#64, loadMemory⟩ (.retired next) :=
  fun h => Outcome.noConfusion
    (Step.eq_unsupported_of_sp_misaligned fetch_load_1014 decode_396003e0 rfl (by decide) h)

/-- A step at `LDRB W1, [X0]` with X0 = `0x2001` and SP = `0x7ff8`, misaligned: the step
retires as in `step_accepts_ldrb_offset`, and the stack pointer is still `0x7ff8`. The
base register is not 31, so the premise about the stack pointer holds with no proof. -/
theorem step_accepts_ldrb_offset_sp_misaligned :
    Step ⟨(loadCore 0x7ff8#64 0x1000#64).writeX .w64 0 0x2001#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x7ff8#64 0x1000#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0xFF#64).setPC 0x1004#64, loadMemory⟩) :=
  .executes fetch_load_1000 decode_39400001 (by decide)
    (.ldrbOffset (byte := 0xFF#8) 1 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- The mistake: the guard for the stack pointer on every load. This load does not use
the stack pointer, so `unsupported` is not allowed, with any word. -/
theorem step_ldrb_offset_sp_misaligned_rejects_unsupported (word : BitVec 32) :
    ¬ Step ⟨(loadCore 0x7ff8#64 0x1000#64).writeX .w64 0 0x2001#64, loadMemory⟩
      (.unsupported word) :=
  fun h => (Step.execRel_of_fetch_decode fetch_load_1000 decode_39400001 (by decide)
    nofun h).ne_unsupported word rfl

/-- A step at `LDRB WZR, [X0]` with X0 = `0x2001` and SP = `0x7ff8`: the byte is read and
dropped, and only the PC changes, to `0x101c`. Register 31 is the target here, not the
base, so the rule `executes` asks nothing of the stack pointer. -/
theorem step_accepts_ldrb_zr :
    Step ⟨(loadCore 0x7ff8#64 0x1018#64).writeX .w64 0 0x2001#64, loadMemory⟩
      (.retired ⟨((loadCore 0x7ff8#64 0x1018#64).writeX .w64 0 0x2001#64).setPC 0x101c#64,
        loadMemory⟩) :=
  .executes fetch_load_1018 decode_3940001f (by decide)
    (.ldrbOffset (byte := 0xFF#8) 31 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- The mistake: the guard for the stack pointer applied when register 31 is the target.
`unsupported` is not allowed there, with any word. -/
theorem step_ldrb_zr_rejects_unsupported (word : BitVec 32) :
    ¬ Step ⟨(loadCore 0x7ff8#64 0x1018#64).writeX .w64 0 0x2001#64, loadMemory⟩
      (.unsupported word) :=
  fun h => (Step.execRel_of_fetch_decode fetch_load_1018 decode_3940001f (by decide)
    nofun h).ne_unsupported word rfl

/-- A step at `LDRB WZR, [X0]` with X0 = `0x3000`, where the bytes may be written and not
read: the rule `ldrbOffsetFault` gives `dataFault`. -/
theorem step_accepts_ldrb_zr_not_readable :
    Step ⟨(loadCore 0x8000#64 0x1018#64).writeX .w64 0 0x3000#64, loadMemory⟩ .dataFault :=
  .executes fetch_load_1018 decode_3940001f (by decide)
    (.ldrbOffsetFault 31 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- The mistake: the load dropped because its target is the zero register. A model that
did not read would retire. The rules allow `dataFault` only (`Step.ldrb_zr_fault`), so no
outcome that retires is allowed, with any next state. -/
theorem step_ldrb_zr_not_readable_rejects_retired (next : MState) :
    ¬ Step ⟨(loadCore 0x8000#64 0x1018#64).writeX .w64 0 0x3000#64, loadMemory⟩
      (.retired next) :=
  fun h => Outcome.noConfusion
    (Step.ldrb_zr_fault fetch_load_1018 decode_3940001f (by decide) nofun
      (by simp only [aarch64_image]; decide) h)

/-- A step at `LDRB WZR, [X0]` with X0 = `0x4000`, an address in no region: `dataFault`. -/
theorem step_accepts_ldrb_zr_unmapped :
    Step ⟨(loadCore 0x8000#64 0x1018#64).writeX .w64 0 0x4000#64, loadMemory⟩ .dataFault :=
  .executes fetch_load_1018 decode_3940001f (by decide)
    (.ldrbOffsetFault 31 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- No outcome that retires is allowed there either, with any next state. -/
theorem step_ldrb_zr_unmapped_rejects_retired (next : MState) :
    ¬ Step ⟨(loadCore 0x8000#64 0x1018#64).writeX .w64 0 0x4000#64, loadMemory⟩
      (.retired next) :=
  fun h => Outcome.noConfusion
    (Step.ldrb_zr_fault fetch_load_1018 decode_3940001f (by decide) nofun
      (by simp only [aarch64_image]; decide) h)

/-- A step at `LDRB W1, [X0]` with X0 = `0x3000`: the region may be written and not read,
and the rule `ldrbOffsetFault` gives `dataFault`. -/
theorem step_accepts_ldrb_not_readable :
    Step ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x3000#64, loadMemory⟩ .dataFault :=
  .executes fetch_load_1000 decode_39400001 (by decide)
    (.ldrbOffsetFault 1 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- A step at `LDRB W2, [X1, #1]!` with X1 = `0x200f`: the address `0x2010` is one byte
past the data region, and the rule `ldrbPreFault` gives `dataFault`. -/
theorem step_accepts_ldrb_pre_unmapped :
    Step ⟨(loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x200f#64, loadMemory⟩ .dataFault :=
  .executes fetch_load_1004 decode_38401c22 (by decide)
    (.ldrbPreFault 2 1 1#9 (by simp only [aarch64_image]; decide)) nofun

/-- A step at `LDRB W2, [X1], #1` with the same X1 = `0x200f`: post-index reads the last
byte of the region, `0c`, and retires. X2 = `0x0C`, X1 = `0x2010`, and the PC at
`0x100c`. -/
theorem step_accepts_ldrb_post_last_byte :
    Step ⟨(loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x200f#64, loadMemory⟩
      (.retired ⟨((((loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x200f#64).writeX .w64 2
        0x0C#64).writeX .w64 1 0x2010#64).setPC 0x100c#64, loadMemory⟩) :=
  .executes fetch_load_1008 decode_38401422 (by decide)
    (.ldrbPost (byte := 0x0C#8) 2 1 1#9 (by simp only [aarch64_image]; decide)) nofun

/-- A step at the word `38401c21`, `LDRB W1, [X1, #1]!`: `decode` gives `none` for it
(writeback with the base register as the target), and the rule `decodeRejects` gives
`unsupported` with the word. -/
theorem step_accepts_ldrb_overlap_unsupported :
    Step ⟨(loadCore 0x8000#64 0x1030#64).writeX .w64 1 0x2000#64, loadMemory⟩
      (.unsupported 0x38401c21#32) :=
  .decodeRejects fetch_load_1030 decode_38401c21

/-- Whatever state a step at `LDRB W1, [X0]` retires with, bits 63:8 of X1 are zero in it.
X1 held `0xA5A5A5A5_A5A5A501` before. This is `Step.ldrb_high` on the fixture word. -/
theorem step_ldrb_clears_upper {next : MState}
    (h : Step ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64, loadMemory⟩
      (.retired next)) : (next.core.readX .w64 1#5).extractLsb' 8 56 = 0#56 :=
  Step.ldrb_high fetch_load_1000 decode_39400001 (by decide) h

/-- Whatever state a step at `LDRB W2, [X1, #1]!` retires with, the memory and the flags
are those before the step. This is `Step.ldrb_frame` on the fixture word. -/
theorem step_ldrb_keeps_memory_and_flags {next : MState}
    (h : Step ⟨(loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x2000#64, loadMemory⟩
      (.retired next)) :
    next.memory = loadMemory ∧ next.core.nzcv = ⟨true, false, true, false⟩ :=
  Step.ldrb_frame fetch_load_1004 decode_38401c22 h

/-- A step at `CBZ W1` with X1 = 0: the rule `cbzTaken`. The PC moves from `0x101c` to
`0x101c + 24 = 0x1034`. -/
theorem step_accepts_cbz_taken :
    Step ⟨(loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x0#64, loadMemory⟩
      (.retired ⟨((loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x0#64).setPC 0x1034#64,
        loadMemory⟩) :=
  .executes fetch_load_101c decode_340000c1 (by decide) (.cbzTaken .w32 1 6#19 (by decide))
    nofun

/-- The mistake: the offset added to the address of the next instruction. The CBZ is at
`0x101c` and the next instruction at `0x1020`; `0x1020 + 24` is `0x1038`. The rules add
the offset to the address of the CBZ itself and give `0x1034`. -/
theorem step_cbz_taken_rejects_next_base :
    ¬ Step ⟨(loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x0#64, loadMemory⟩
      (.retired ⟨((loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x0#64).setPC 0x1038#64,
        loadMemory⟩) :=
  fun h => (Step.execRel_of_retired fetch_load_101c decode_340000c1 h).cbz_inv.elim
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- A step at the same word with X1 = `0xDEADBEEF_00000000`: W1 is zero, so the rule
`cbzTaken` applies and the PC is at `0x1034`. -/
theorem step_accepts_cbz_taken_upper :
    Step ⟨(loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0xDEADBEEF00000000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0xDEADBEEF00000000#64).setPC
        0x1034#64, loadMemory⟩) :=
  .executes fetch_load_101c decode_340000c1 (by decide) (.cbzTaken .w32 1 6#19 (by decide))
    nofun

/-- The mistake: the 32-bit form testing all 64 bits. X1 is not zero, so the branch would
not be taken and the PC would be `0x1020`. The rules test W1, which is zero, and give
`0x1034`. -/
theorem step_cbz_taken_upper_rejects_fallthrough :
    ¬ Step ⟨(loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0xDEADBEEF00000000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0xDEADBEEF00000000#64).setPC
        0x1020#64, loadMemory⟩) :=
  fun h => (Step.execRel_of_retired fetch_load_101c decode_340000c1 h).cbz_inv.elim
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- A step at the same word with X1 = 1: the rule `cbzNotTaken`. The PC moves to
`0x1020`. -/
theorem step_accepts_cbz_not_taken :
    Step ⟨(loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x1#64, loadMemory⟩
      (.retired ⟨((loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x1#64).setPC 0x1020#64,
        loadMemory⟩) :=
  .executes fetch_load_101c decode_340000c1 (by decide)
    (.cbzNotTaken .w32 1 6#19 (by decide)) nofun

/-- The mistake: CBZ read as CBNZ. With X1 = 1 a CBNZ would branch to `0x1034`. The rule
for the taken CBZ does not apply, and the rule that applies gives `0x1020`. -/
theorem step_cbz_not_taken_rejects_target :
    ¬ Step ⟨(loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x1#64, loadMemory⟩
      (.retired ⟨((loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x1#64).setPC 0x1034#64,
        loadMemory⟩) :=
  fun h => (Step.execRel_of_retired fetch_load_101c decode_340000c1 h).cbz_inv.elim
    (fun e => absurd e.1 (by decide))
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))

/-- A step at `CBNZ W2` with X2 = `0x61`: the rule `cbnzTaken`. The offset is `-4`, and
the PC moves from `0x1020` back to `0x101c`. -/
theorem step_accepts_cbnz_taken :
    Step ⟨(loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x61#64, loadMemory⟩
      (.retired ⟨((loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x61#64).setPC 0x101c#64,
        loadMemory⟩) :=
  .executes fetch_load_1020 decode_35ffffe2 (by decide)
    (.cbnzTaken .w32 2 0x7ffff#19 (by decide)) nofun

/-- A step at the same word with X2 = 0: the rule `cbnzNotTaken`. The PC moves to
`0x1024`. -/
theorem step_accepts_cbnz_not_taken :
    Step ⟨(loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x0#64, loadMemory⟩
      (.retired ⟨((loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x0#64).setPC 0x1024#64,
        loadMemory⟩) :=
  .executes fetch_load_1020 decode_35ffffe2 (by decide)
    (.cbnzNotTaken .w32 2 0x7ffff#19 (by decide)) nofun

/-- The mistake: CBNZ read as CBZ. With X2 = 0 a CBZ would branch back to `0x101c`. The
rule for the taken CBNZ does not apply, and the rule that applies gives `0x1024`. -/
theorem step_cbnz_not_taken_rejects_target :
    ¬ Step ⟨(loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x0#64, loadMemory⟩
      (.retired ⟨((loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x0#64).setPC 0x101c#64,
        loadMemory⟩) :=
  fun h => (Step.execRel_of_retired fetch_load_1020 decode_35ffffe2 h).cbnz_inv.elim
    (fun e => absurd e.1 (by decide))
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))

/-- A step at the same word with X2 = `0x00000001_00000000`: W2 is zero, so the rule
`cbnzNotTaken` applies and the PC is at `0x1024`. -/
theorem step_accepts_cbnz_not_taken_upper :
    Step ⟨(loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x100000000#64, loadMemory⟩
      (.retired ⟨((loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x100000000#64).setPC
        0x1024#64, loadMemory⟩) :=
  .executes fetch_load_1020 decode_35ffffe2 (by decide)
    (.cbnzNotTaken .w32 2 0x7ffff#19 (by decide)) nofun

/-- Whatever state a step at the `CBZ W1` retires with, and whatever X1 holds, it is the
state before with the PC set, and the memory is the same: no register, no flag and no byte
is written. This is `Step.compareBranch_pc_only` on the fixture word. -/
theorem step_cbz_pc_only (x1 : BitVec 64) {next : MState}
    (h : Step ⟨(loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 x1, loadMemory⟩ (.retired next)) :
    next.core = ((loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 x1).setPC next.core.pc ∧
      next.memory = loadMemory :=
  Step.compareBranch_pc_only fetch_load_101c decode_340000c1 h

/-- A step at `MOVZ W1, #0x8001, LSL #16` with X1 = `0xDEADBEEF_DEADBEEF`: the rule
`movz`. X1 = `0x00000000_80010000`, and the PC at `0x1028`. -/
theorem step_accepts_movz :
    Step ⟨(loadCore 0x7ff8#64 0x1024#64).writeX .w64 1 0xDEADBEEFDEADBEEF#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x7ff8#64 0x1024#64).writeX .w64 1 0xDEADBEEFDEADBEEF#64).writeX
        .w64 1 0x0000000080010000#64).setPC 0x1028#64, loadMemory⟩) :=
  .executes fetch_load_1024 decode_52b00021 (by decide)
    (.movz ⟨(loadCore 0x7ff8#64 0x1024#64).writeX .w64 1 0xDEADBEEFDEADBEEF#64, loadMemory⟩
      .w32 1 0x8001#16 1#2) nofun

/-- Whatever state a step at that MOVZ retires with, bits 63:32 of X1 are zero in it. X1
held `0xDEADBEEF_DEADBEEF` before. This is `Step.moveWide_w32_high` on the fixture
word. -/
theorem step_movz_clears_upper {next : MState}
    (h : Step ⟨(loadCore 0x7ff8#64 0x1024#64).writeX .w64 1 0xDEADBEEFDEADBEEF#64, loadMemory⟩
      (.retired next)) : (next.core.readX .w64 1#5).extractLsb' 32 32 = 0#32 :=
  Step.moveWide_w32_high fetch_load_1024 decode_52b00021 h

/-- A step at `NOP`: the rule `nop`. Only the PC changes, from `0x1028` to `0x102c`. -/
theorem step_accepts_nop :
    Step ⟨loadCore 0x7ff8#64 0x1028#64, loadMemory⟩
      (.retired ⟨(loadCore 0x7ff8#64 0x1028#64).setPC 0x102c#64, loadMemory⟩) :=
  .executes fetch_load_1028 decode_d503201f (by decide)
    (.nop ⟨loadCore 0x7ff8#64 0x1028#64, loadMemory⟩) nofun

/-- The mistake: the PC not advanced, for a whole step. The step at the NOP must not leave
the state as it was. -/
theorem step_nop_rejects_pc_not_advanced :
    ¬ Step ⟨loadCore 0x7ff8#64 0x1028#64, loadMemory⟩
      (.retired ⟨loadCore 0x7ff8#64 0x1028#64, loadMemory⟩) :=
  fun h => absurd (congrArg (·.core.pc) (Outcome.retired.inj
    (Step.execRel_of_retired fetch_load_1028 decode_d503201f h).nop_inv)) (by decide)

/-- A step at the word `d503241f`, the hint word of BTI: `decode` gives `none` for it, and
the rule `decodeRejects` gives `unsupported` with the word. The model makes no claim; it
does not say that the word is UNDEFINED. -/
theorem step_accepts_hint_unsupported :
    Step ⟨loadCore 0x8000#64 0x102c#64, loadMemory⟩ (.unsupported 0xd503241f#32) :=
  .decodeRejects fetch_load_102c decode_d503241f

/-! ### More loads, the stack pointer in every form, and the last instruction address

The memories are `loadMemory`, `stackMemory`, `lastLdrbMemory`, `lastLdrbSpMemory` and
`lastCbzMemory` of `Silmaril.Machine.AArch64.Step.Examples.Defs`. As above, an example
`step_accepts_…` here has the state and the outcome of the example `step_…` of
`Silmaril.Machine.AArch64.Step.Examples.Thms`. -/

/-- A step at `LDRB W1, [X0]` with X0 = `0x1800`, in the region that may be read and not
written: the rule `ldrbOffset` with the byte `5a`. X1 = `0x5A`. -/
theorem step_accepts_ldrb_read_only :
    Step ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x1800#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x1800#64).writeX .w64 1
        0x5A#64).setPC 0x1004#64, loadMemory⟩) :=
  .executes fetch_load_1000 decode_39400001 (by decide)
    (.ldrbOffset (byte := 0x5A#8) 1 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- A step at `LDRB W1, [X0]` with X0 = `0x1000`, the address of the instruction: the code
may be read, and the byte there is `01`. X1 = `0x01`. -/
theorem step_accepts_ldrb_from_code :
    Step ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x1000#64, loadMemory⟩
      (.retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x1000#64).writeX .w64 1
        0x01#64).setPC 0x1004#64, loadMemory⟩) :=
  .executes fetch_load_1000 decode_39400001 (by decide)
    (.ldrbOffset (byte := 0x01#8) 1 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- A step at `LDRB W0, [SP]` with SP = `0x7ff0`, a multiple of 16: the byte at `0x7ff0`
is `f0`, and X0 = `0xF0`. -/
theorem step_accepts_ldrb_sp_low :
    Step ⟨loadCore 0x7ff0#64 0x100c#64, loadMemory⟩
      (.retired ⟨((loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0xF0#64).setPC 0x1010#64,
        loadMemory⟩) :=
  .executes fetch_load_100c decode_394003e0 (by decide)
    (.ldrbOffset (byte := 0xF0#8) 0 31 0#12 (by simp only [aarch64_image]; decide)) (by decide)

/-- A step at `LDRB W0, [SP], #1` with SP = `0x8001`: the rule `spMisaligned` gives
`unsupported` with the word. The rule is for every form of the load. -/
theorem step_accepts_ldrb_sp_post_misaligned :
    Step ⟨loadCore 0x8001#64 0x1010#64, loadMemory⟩ (.unsupported 0x384017e0#32) :=
  .spMisaligned fetch_load_1010 decode_384017e0 rfl (by decide)

/-- A step at `LDRB W0, [SP, #16]!` with SP = `0x7ff0`: the rule `ldrbPre` with the byte
`3c` at `0x8000`. X0 = `0x3C`, the stack pointer becomes `0x8000`, and the PC is at
`0x1004`. -/
theorem step_accepts_ldrb_sp_pre :
    Step ⟨loadCore 0x7ff0#64 0x1000#64, stackMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x3C#64).writeSP .w64
        0x8000#64).setPC 0x1004#64, stackMemory⟩) :=
  .executes fetch_stack_1000 decode_38410fe0 (by decide)
    (.ldrbPre (byte := 0x3C#8) 0 31 0x010#9 (by simp only [aarch64_image]; decide)) (by decide)

/-- A step at the same word with SP = `0x7ff8`: the rule `spMisaligned` gives `unsupported`
with the word, although the byte at `0x8008` could be read. -/
theorem step_accepts_ldrb_sp_pre_misaligned :
    Step ⟨loadCore 0x7ff8#64 0x1000#64, stackMemory⟩ (.unsupported 0x38410fe0#32) :=
  .spMisaligned fetch_stack_1000 decode_38410fe0 rfl (by decide)

/-- The mistake: the guard left out for the pre-index form. No outcome that retires is
allowed there, with any next state. -/
theorem step_ldrb_sp_pre_misaligned_rejects_retired (next : MState) :
    ¬ Step ⟨loadCore 0x7ff8#64 0x1000#64, stackMemory⟩ (.retired next) :=
  fun h => Outcome.noConfusion
    (Step.eq_unsupported_of_sp_misaligned fetch_stack_1000 decode_38410fe0 rfl (by decide) h)

/-- A step at `LDRB W0, [SP, #5]` with SP = `0x8000`: the stack pointer is a multiple of
16 and the address `0x8005` is not. The load is executed: X0 = `0x05`. -/
theorem step_accepts_ldrb_sp_odd_offset :
    Step ⟨loadCore 0x8000#64 0x1004#64, stackMemory⟩
      (.retired ⟨((loadCore 0x8000#64 0x1004#64).writeX .w64 0 0x05#64).setPC 0x1008#64,
        stackMemory⟩) :=
  .executes fetch_stack_1004 decode_394017e0 (by decide)
    (.ldrbOffset (byte := 0x05#8) 0 31 5#12 (by simp only [aarch64_image]; decide)) (by decide)

/-- The mistake: the alignment tested on the address that is read. `0x8005` is not a
multiple of 16, so such a model would not execute the load. With the stack pointer aligned
no rule gives `unsupported`, with any word. -/
theorem step_ldrb_sp_odd_offset_rejects_unsupported (word : BitVec 32) :
    ¬ Step ⟨loadCore 0x8000#64 0x1004#64, stackMemory⟩ (.unsupported word) :=
  fun h => (Step.execRel_of_fetch_decode fetch_stack_1004 decode_394017e0 (by decide)
    (by decide) h).ne_unsupported word rfl

/-- A step at the same word with SP = `0x7ffb`: the address `0x8000` is a multiple of 16
and the stack pointer is not. The rule `spMisaligned` gives `unsupported` with the word. -/
theorem step_accepts_ldrb_sp_odd_misaligned :
    Step ⟨loadCore 0x7ffb#64 0x1004#64, stackMemory⟩ (.unsupported 0x394017e0#32) :=
  .spMisaligned fetch_stack_1004 decode_394017e0 rfl (by decide)

/-- The mistake, the other way round: the address `0x8000` is aligned, so a model that
tested the address would read the byte `3c` there and retire. No outcome that retires is
allowed, with any next state. -/
theorem step_ldrb_sp_odd_misaligned_rejects_retired (next : MState) :
    ¬ Step ⟨loadCore 0x7ffb#64 0x1004#64, stackMemory⟩ (.retired next) :=
  fun h => Outcome.noConfusion
    (Step.eq_unsupported_of_sp_misaligned fetch_stack_1004 decode_394017e0 rfl (by decide) h)

/-- A step at `LDRB W1, [X0]` with X0 = `0x3000`, where the bytes may be executed and not
read: the rule `ldrbOffsetFault` gives `dataFault`. -/
theorem step_accepts_ldrb_execute_only :
    Step ⟨(loadCore 0x8000#64 0x1008#64).writeX .w64 0 0x3000#64, stackMemory⟩ .dataFault :=
  .executes fetch_stack_1008 decode_39400001 (by decide)
    (.ldrbOffsetFault 1 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- The mistake: execute permission taken for read permission. The bytes at `0x3000` are
`c0 03 5f d6`; a model that read them would give X1 = `0xC0` and retire. The load fails,
so the rules allow `dataFault` only (`ldrb_offset_fault_only`), and no outcome that retires
is allowed, with any next state. -/
theorem step_ldrb_execute_only_rejects_retired (next : MState) :
    ¬ Step ⟨(loadCore 0x8000#64 0x1008#64).writeX .w64 0 0x3000#64, stackMemory⟩
      (.retired next) :=
  fun h => Outcome.noConfusion (ldrb_offset_fault_only (by simp only [aarch64_image]; decide)
    (Step.execRel_of_retired fetch_stack_1008 decode_39400001 h))

/-- A step at `LDRB W1, [X0]` at the last instruction address, with X0 = `0x2000`, where
nothing is mapped: the rule `lastAddress` gives `unsupported` with the word. -/
theorem step_accepts_ldrb_last_address :
    Step ⟨(loadCore 0x8000#64 0xFFFFFFFFFFFFFFFC#64).writeX .w64 0 0x2000#64, lastLdrbMemory⟩
      (.unsupported 0x39400001#32) :=
  .lastAddress fetch_lastLdrb rfl

/-- The mistake: the load executed at the last instruction address. It would fail, and the
outcome would be `dataFault`. At that address the rules allow `unsupported` only. -/
theorem step_ldrb_last_address_rejects_dataFault :
    ¬ Step ⟨(loadCore 0x8000#64 0xFFFFFFFFFFFFFFFC#64).writeX .w64 0 0x2000#64,
      lastLdrbMemory⟩ .dataFault :=
  fun h => Outcome.noConfusion (Step.eq_unsupported_of_last_address fetch_lastLdrb rfl h)

/-- A step at `LDRB W0, [SP]` at the last instruction address with SP = `0x7ff8`: the rule
`lastAddress` gives `unsupported` with the word. -/
theorem step_accepts_ldrb_sp_last_address :
    Step ⟨loadCore 0x7ff8#64 0xFFFFFFFFFFFFFFFC#64, lastLdrbSpMemory⟩
      (.unsupported 0x394003e0#32) :=
  .lastAddress fetch_lastLdrbSp rfl

/-- The same outcome from the rule `spMisaligned`, which has no premise about the PC. Here
the two rules overlap, and they give the same outcome. -/
theorem step_accepts_ldrb_sp_last_address_misaligned :
    Step ⟨loadCore 0x7ff8#64 0xFFFFFFFFFFFFFFFC#64, lastLdrbSpMemory⟩
      (.unsupported 0x394003e0#32) :=
  .spMisaligned fetch_lastLdrbSp decode_394003e0 rfl (by decide)

/-- A step at `CBZ XZR` at the last instruction address: the rule `lastAddress` gives
`unsupported` with the word. -/
theorem step_accepts_cbz_last_address :
    Step ⟨loadCore 0x8000#64 0xFFFFFFFFFFFFFFFC#64, lastCbzMemory⟩
      (.unsupported 0xb4ffffff#32) :=
  .lastAddress fetch_lastCbz rfl

/-- The mistake: the guard at the last instruction address only for instructions that do
not branch. The CBZ there would be taken and would set the PC itself; it must not retire,
with any next state. -/
theorem step_cbz_last_address_rejects_retired (next : MState) :
    ¬ Step ⟨loadCore 0x8000#64 0xFFFFFFFFFFFFFFFC#64, lastCbzMemory⟩ (.retired next) :=
  fun h => Outcome.noConfusion (Step.eq_unsupported_of_last_address fetch_lastCbz rfl h)

/-! ### BRK and ADD (immediate)

The memory is `storeMemory` and the states are `loadCore sp pc`, both of
`Silmaril.Machine.AArch64.Step.Examples.Defs`; the facts about the memory are
`fetch_store_1000` and the others of `Silmaril.Machine.AArch64.Step.Examples.Thms`. -/

/-- A step at `BRK #1000`: the rule `executes` with the rule `brk`. The outcome is
`trapped 1000`. -/
theorem step_accepts_brk :
    Step ⟨loadCore 0x7ff0#64 0x1000#64, storeMemory⟩ (.trapped 1000#16) :=
  .executes fetch_store_1000 decode_d4207d00 (by decide) (.brk _ _) nofun

/-- The mistake: BRK advances the PC and retires. The rules allow `trapped 1000` only, so
no outcome that retires is allowed, with any next state. -/
theorem step_brk_rejects_retired (next : MState) :
    ¬ Step ⟨loadCore 0x7ff0#64 0x1000#64, storeMemory⟩ (.retired next) :=
  fun h => nomatch (Step.execRel_of_fetch_decode fetch_store_1000 decode_d4207d00 (by decide)
    nofun h).brk_inv

/-- The mistake: `trapped` with another immediate. The word holds 1000; `trapped 1001` is
not allowed. -/
theorem step_brk_rejects_other_imm :
    ¬ Step ⟨loadCore 0x7ff0#64 0x1000#64, storeMemory⟩ (.trapped 1001#16) :=
  fun h => absurd (Outcome.trapped.inj (Step.execRel_of_fetch_decode fetch_store_1000
    decode_d4207d00 (by decide) nofun h).brk_inv) (by decide)

/-- A step at the PC `0x1002`, inside the BRK word: the rule `fetchFails`. The outcome is
`fetchFault`, not `trapped`: the alignment of the PC is checked before anything is
decoded. -/
theorem step_accepts_brk_misaligned :
    Step ⟨loadCore 0x7ff0#64 0x1002#64, storeMemory⟩ .fetchFault :=
  .fetchFails (fetch_eq_none_of_misaligned (by decide))

/-- A step at `ADD X0, SP, #16` with SP = `0x7ff0`: X0 = `0x8000`, and the PC moves from
`0x1004` to `0x1008`. -/
theorem step_accepts_add_x0_sp :
    Step ⟨loadCore 0x7ff0#64 0x1004#64, storeMemory⟩
      (.retired ⟨((loadCore 0x7ff0#64 0x1004#64).writeX .w64 0 0x8000#64).setPC 0x1008#64,
        storeMemory⟩) :=
  .executes fetch_store_1004 decode_910043e0 (by decide) (.addImm _ .w64 0 31 16#12 false)
    nofun

/-- The mistake: register 31 as the source read as the zero register, so that X0 =
`0 + 16 = 0x10`. The rules give X0 = `0x8000`, the stack pointer plus 16. -/
theorem step_add_x0_sp_rejects_zr :
    ¬ Step ⟨loadCore 0x7ff0#64 0x1004#64, storeMemory⟩
      (.retired ⟨((loadCore 0x7ff0#64 0x1004#64).writeX .w64 0 0x10#64).setPC 0x1008#64,
        storeMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj
    ((Step.execRel_of_retired fetch_store_1004 decode_910043e0 h).addImm_inv))) (by decide)

/-- A step at `ADD SP, SP, #16` with SP = `0x7ff0`: SP = `0x8000`, no X register changes,
and the PC moves from `0x1008` to `0x100c`. -/
theorem step_accepts_add_sp_sp :
    Step ⟨loadCore 0x7ff0#64 0x1008#64, storeMemory⟩
      (.retired ⟨((loadCore 0x7ff0#64 0x1008#64).writeSP .w64 0x8000#64).setPC 0x100c#64,
        storeMemory⟩) :=
  .executes fetch_store_1008 decode_910043ff (by decide) (.addImm _ .w64 31 31 16#12 false)
    nofun

/-- The same step with SP = `0x7ff8`, not a multiple of 16: it retires with SP = `0x8008`.
The last premise of `executes` holds with no proof (`nofun`): ADD (immediate) does not call
`CheckSPAlignment()`, so the rule `spMisaligned` does not apply to it. -/
theorem step_accepts_add_sp_sp_misaligned :
    Step ⟨loadCore 0x7ff8#64 0x1008#64, storeMemory⟩
      (.retired ⟨((loadCore 0x7ff8#64 0x1008#64).writeSP .w64 0x8008#64).setPC 0x100c#64,
        storeMemory⟩) :=
  .executes fetch_store_1008 decode_910043ff (by decide) (.addImm _ .w64 31 31 16#12 false)
    nofun

/-- A step at `ADD W0, W1, #1` with X1 = `0x00000001_FFFFFFFF`: the 32-bit sum of bits
31:0 of X1 and 1 wraps to 0, and bits 63:32 of X0 become zero, so X0 = 0; the flags stay
N=1 Z=0 C=1 V=0. The PC moves from `0x103c` to `0x1040`. -/
theorem step_accepts_add_w :
    Step ⟨(loadCore 0x7ff0#64 0x103c#64).writeX .w64 1 0x00000001FFFFFFFF#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x103c#64).writeX .w64 1 0x00000001FFFFFFFF#64).writeX
        .w64 0 0x0#64).setPC 0x1040#64, storeMemory⟩) :=
  .executes fetch_store_103c decode_11000420 (by decide) (.addImm _ .w32 0 1 1#12 false)
    nofun

/-- The mistake: the 32-bit ADD done at 64 bits. `0x00000001_FFFFFFFF + 1` is
`0x00000002_00000000` at 64 bits. The rules give X0 = 0: the sum is on 32 bits. -/
theorem step_add_w_rejects_64bit :
    ¬ Step ⟨(loadCore 0x7ff0#64 0x103c#64).writeX .w64 1 0x00000001FFFFFFFF#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x103c#64).writeX .w64 1 0x00000001FFFFFFFF#64).writeX
        .w64 0 0x0000000200000000#64).setPC 0x1040#64, storeMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj
    ((Step.execRel_of_retired fetch_store_103c decode_11000420 h).addImm_inv))) (by decide)

/-- A step at `BRK #1000` at the last instruction address: the rule `lastAddress` gives
`unsupported` with the word. -/
theorem step_accepts_brk_last_address :
    Step ⟨loadCore 0x7ff0#64 0xFFFFFFFFFFFFFFFC#64, lastBrkMemory⟩
      (.unsupported 0xd4207d00#32) :=
  .lastAddress fetch_lastBrk rfl

/-- The mistake: a BRK at the last instruction address that traps. The guard at that
address is for every fetched word, so `trapped 1000` is not allowed there. -/
theorem step_brk_last_address_rejects_trapped :
    ¬ Step ⟨loadCore 0x7ff0#64 0xFFFFFFFFFFFFFFFC#64, lastBrkMemory⟩ (.trapped 1000#16) :=
  fun h => Outcome.noConfusion (Step.eq_unsupported_of_last_address fetch_lastBrk rfl h)

/-- A step at the same `BRK #1000` at `0xFFFFFFFFFFFFFFF8`, one instruction before the last
instruction address: the rule `executes` with the rule `brk`. The outcome is
`trapped 1000`. -/
theorem step_accepts_brk_near_last :
    Step ⟨loadCore 0x7ff0#64 0xFFFFFFFFFFFFFFF8#64, nearLastBrkMemory⟩ (.trapped 1000#16) :=
  .executes fetch_nearLastBrk decode_d4207d00 (by decide) (.brk _ _) nofun

/-- Whatever state fetches the word `910043ff`, `ADD SP, SP, #16`, and retires: every X
register reads as before. This is `Step.addImm_sp_dest` on the word, for every state, with
any stack pointer. -/
theorem step_add_sp_keeps_registers {m next : MState}
    (fetched : fetch m.memory m.core.pc = some 0x910043ff#32) (h : Step m (.retired next)) :
    ∀ r, next.core.readX .w64 r = m.core.readX .w64 r :=
  (Step.addImm_sp_dest fetched decode_910043ff h).2.1

/-! ### LDR and STR (immediate)

The memory is `storeMemory`, and for one example the memory after a store. The premise of a
rule for LDR is a fact about the memory, proved by the recipe; the premise of a rule for
STR that retires is `Image.store_memory_eq_some`. -/

/-- A step at the state of `step_ldr_x`: the rule `executes` with the rule `ldrOffset`. The
outcome is the one of the runner example: the value loaded, the registers written, and the
memory as before. -/
theorem step_accepts_ldr_x :
    Step ⟨(loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0x2000#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x8877665544332211#64).setPC 0x1010#64,
        storeMemory⟩) :=
  .executes fetch_store_100c decode_f9400001 (by decide)
    (.ldrOffset .w64 (value := 0x8877665544332211#64) 1 0 0#12
      (by simp only [aarch64_image]; decide)) nofun

/-- A step at the state of `step_ldr_w`: the rule `executes` with the rule `ldrOffset`. The
outcome is the one of the runner example: the value loaded, the registers written, and the
memory as before. -/
theorem step_accepts_ldr_w :
    Step ⟨(loadCore 0x7ff0#64 0x1010#64).writeX .w64 0 0x2000#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1010#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x0000000044332211#64).setPC 0x1014#64,
        storeMemory⟩) :=
  .executes fetch_store_1010 decode_b9400001 (by decide)
    (.ldrOffset .w32 (value := 0x44332211#32) 1 0 0#12
      (by simp only [aarch64_image]; decide)) nofun

/-- A step at the state of `step_ldr_w_unaligned`: the rule `executes` with the rule
`ldrOffset`. The outcome is the one of the runner example: the value loaded, the registers
written, and the memory as before. -/
theorem step_accepts_ldr_w_unaligned :
    Step ⟨(loadCore 0x7ff0#64 0x1010#64).writeX .w64 0 0x2001#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1010#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0x0000000055443322#64).setPC 0x1014#64,
        storeMemory⟩) :=
  .executes fetch_store_1010 decode_b9400001 (by decide)
    (.ldrOffset .w32 (value := 0x55443322#32) 1 0 0#12
      (by simp only [aarch64_image]; decide)) nofun

/-- A step at the state of `step_ldr_x_scaled`: the rule `executes` with the rule `ldrOffset`.
The outcome is the one of the runner example: the value loaded, the registers written, and
the memory as before. -/
theorem step_accepts_ldr_x_scaled :
    Step ⟨(loadCore 0x7ff0#64 0x1030#64).writeX .w64 0 0x2000#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1030#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x00ffeeddccbbaa99#64).setPC 0x1034#64,
        storeMemory⟩) :=
  .executes fetch_store_1030 decode_f9400401 (by decide)
    (.ldrOffset .w64 (value := 0x00ffeeddccbbaa99#64) 1 0 1#12
      (by simp only [aarch64_image]; decide)) nofun

/-- A step at the state of `step_ldr_w_scaled`: the rule `executes` with the rule `ldrOffset`.
The outcome is the one of the runner example: the value loaded, the registers written, and
the memory as before. -/
theorem step_accepts_ldr_w_scaled :
    Step ⟨(loadCore 0x7ff0#64 0x1034#64).writeX .w64 0 0x2000#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1034#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x00000000ccbbaa99#64).setPC 0x1038#64,
        storeMemory⟩) :=
  .executes fetch_store_1034 decode_b9400801 (by decide)
    (.ldrOffset .w32 (value := 0xccbbaa99#32) 1 0 2#12
      (by simp only [aarch64_image]; decide)) nofun

/-- A step at the state of `step_ldr_zr_not_readable`: the rule `executes` with the rule
`ldrOffsetFault`. The premise of the rule is that the load fails; the outcome is
`dataFault`. -/
theorem step_accepts_ldr_zr_not_readable :
    Step ⟨(loadCore 0x7ff0#64 0x1014#64).writeX .w64 0 0x3800#64, storeMemory⟩
      .dataFault :=
  .executes fetch_store_1014 decode_f940001f (by decide)
    (.ldrOffsetFault .w64 31 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- A step at `LDR XZR, [X0]` with X0 = `0x2000`, bytes that may be read: the rule
`ldrOffset` with the value that is loaded. The value goes to the zero register, so only
the PC changes, from `0x1014` to `0x1018`. -/
theorem step_accepts_ldr_zr :
    Step ⟨(loadCore 0x7ff0#64 0x1014#64).writeX .w64 0 0x2000#64, storeMemory⟩
      (.retired ⟨((loadCore 0x7ff0#64 0x1014#64).writeX .w64 0 0x2000#64).setPC 0x1018#64,
        storeMemory⟩) :=
  .executes fetch_store_1014 decode_f940001f (by decide)
    (.ldrOffset .w64 (value := 0x8877665544332211#64) 31 0 0#12
      (by simp only [aarch64_image]; decide)) nofun

/-- The same step with SP = `0x7ff8`, not a multiple of 16: it still retires. The last
premise of `executes` holds with no proof (`nofun`): the base register is X0, and register
31 as the target is the zero register, so the instruction does not call
`CheckSPAlignment()`. -/
theorem step_accepts_ldr_zr_sp_misaligned :
    Step ⟨(loadCore 0x7ff8#64 0x1014#64).writeX .w64 0 0x2000#64, storeMemory⟩
      (.retired ⟨((loadCore 0x7ff8#64 0x1014#64).writeX .w64 0 0x2000#64).setPC 0x1018#64,
        storeMemory⟩) :=
  .executes fetch_store_1014 decode_f940001f (by decide)
    (.ldrOffset .w64 (value := 0x8877665544332211#64) 31 0 0#12
      (by simp only [aarch64_image]; decide)) nofun

/-- A step at `LDR X1, [X0]` with X0 = `0x2800`, the region that may be read and not
written: the load succeeds, and X1 = `0xa8a7a6a5_a4a3a2a1`. -/
theorem step_accepts_ldr_read_only :
    Step ⟨(loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0x2800#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0x2800#64).writeX .w64 1
        0xa8a7a6a5a4a3a2a1#64).setPC 0x1010#64, storeMemory⟩) :=
  .executes fetch_store_100c decode_f9400001 (by decide)
    (.ldrOffset .w64 (value := 0xa8a7a6a5a4a3a2a1#64) 1 0 0#12
      (by simp only [aarch64_image]; decide)) nofun

/-- A step at `LDR X1, [X0]` with X0 = `0x2001`, not a multiple of 8: the rule has no
premise about the alignment of the address, and the eight bytes at `0x2001` give X1 =
`0x99887766_55443322`. -/
theorem step_accepts_ldr_x_unaligned :
    Step ⟨(loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0x2001#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0x9988776655443322#64).setPC 0x1010#64, storeMemory⟩) :=
  .executes fetch_store_100c decode_f9400001 (by decide)
    (.ldrOffset .w64 (value := 0x9988776655443322#64) 1 0 0#12
      (by simp only [aarch64_image]; decide)) nofun

/-- A step at `0x3000`, where the bytes may be executed and not read: the word there is
`d65f03c0`, RET, and the rule `executes` with the rule `ret` gives PC = X30 =
`0xA5A5A5A5_A5A5A51E`. A fetch needs execute permission, not read permission. -/
theorem step_accepts_ret_execute_only :
    Step ⟨loadCore 0x7ff0#64 0x3000#64, storeMemory⟩
      (.retired ⟨(loadCore 0x7ff0#64 0x3000#64).setPC 0xA5A5A5A5A5A5A51E#64, storeMemory⟩) :=
  .executes fetch_store_3000 decode_d65f03c0 (by decide) (.ret _ 30) nofun

/-- The mistake: the load dropped because its target is the zero register. A model that
did not read would retire. The rules allow `dataFault` only (`Step.ldr_zr_fault`), so no
outcome that retires is allowed, with any next state. -/
theorem step_ldr_zr_rejects_retired (next : MState) :
    ¬ Step ⟨(loadCore 0x7ff0#64 0x1014#64).writeX .w64 0 0x3800#64, storeMemory⟩
      (.retired next) :=
  fun h => nomatch Step.ldr_zr_fault fetch_store_1014 decode_f940001f (by decide) nofun
    (by simp only [aarch64_image]; decide) h

/-- A step at the state of `step_ldr_x_wraps`: the rule `executes` with the rule
`ldrOffsetFault`. The premise of the rule is that the load fails; the outcome is
`dataFault`. -/
theorem step_accepts_ldr_x_wraps :
    Step ⟨(loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0xFFFFFFFFFFFFFFFC#64, storeMemory⟩
      .dataFault :=
  .executes fetch_store_100c decode_f9400001 (by decide)
    (.ldrOffsetFault .w64 1 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- A step at the state of `step_ldr_w_last`: the rule `executes` with the rule `ldrOffset`.
The outcome is the one of the runner example: the value loaded, the registers written, and
the memory as before. -/
theorem step_accepts_ldr_w_last :
    Step ⟨(loadCore 0x7ff0#64 0x1010#64).writeX .w64 0 0xFFFFFFFFFFFFFFFC#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1010#64).writeX .w64 0 0xFFFFFFFFFFFFFFFC#64).writeX .w64
        1 0x0000000008070605#64).setPC 0x1014#64,
        storeMemory⟩) :=
  .executes fetch_store_1010 decode_b9400001 (by decide)
    (.ldrOffset .w32 (value := 0x08070605#32) 1 0 0#12
      (by simp only [aarch64_image]; decide)) nofun

/-- A step at the state of `step_ldr_post_sp`: the rule `executes` with the rule `ldrPost`. The
outcome is the one of the runner example: the value loaded, the registers written, and the
memory as before. -/
theorem step_accepts_ldr_post_sp :
    Step ⟨loadCore 0x7ff0#64 0x1028#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1028#64).writeX .w64 30 0xf7f6f5f4f3f2f1f0#64).writeSP
        .w64 0x8000#64).setPC 0x102c#64,
        storeMemory⟩) :=
  .executes fetch_store_1028 decode_f84107fe (by decide)
    (.ldrPost .w64 (value := 0xf7f6f5f4f3f2f1f0#64) 30 31 16#9
      (by simp only [aarch64_image]; decide)) (fun _ => by decide)

/-- A step at the word of `step_ldr_post_sp_misaligned` with the misaligned stack pointer: the
rule `spMisaligned`. The outcome is `unsupported` with the word. -/
theorem step_accepts_ldr_post_sp_misaligned :
    Step ⟨loadCore 0x7ff8#64 0x1028#64, storeMemory⟩
      (.unsupported 0xf84107fe#32) :=
  .spMisaligned fetch_store_1028 decode_f84107fe rfl (by decide)

/-- A step at the state of `step_ldr_post`: the rule `executes` with the rule `ldrPost`. The
outcome is the one of the runner example: the value loaded, the registers written, and the
memory as before. -/
theorem step_accepts_ldr_post :
    Step ⟨(loadCore 0x7ff0#64 0x102c#64).writeX .w64 0 0x2000#64, storeMemory⟩
      (.retired ⟨((((loadCore 0x7ff0#64 0x102c#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x8877665544332211#64).writeX .w64 0 0x2008#64).setPC 0x1030#64,
        storeMemory⟩) :=
  .executes fetch_store_102c decode_f8408401 (by decide)
    (.ldrPost .w64 (value := 0x8877665544332211#64) 1 0 8#9
      (by simp only [aarch64_image]; decide)) nofun

/-- Whatever state fetches the word `f9400001`, `LDR X1, [X0]`, and retires: the memory
after the step is the memory before it. A load does not write. This is
`Step.memory_unchanged` on the word, for every state; the hypothesis that the instruction
is no STR is closed by `nofun`. -/
theorem step_ldr_x_keeps_memory {m next : MState}
    (fetched : fetch m.memory m.core.pc = some 0xf9400001#32) (h : Step m (.retired next)) :
    next.memory = m.memory :=
  Step.memory_unchanged fetched decode_f9400001 (fun _ _ _ _ => nofun) h

/-- Whatever state fetches the word `b9400001`, `LDR W1, [X0]`, and retires: bits 63:32 of
X1 are zero after it. This is `Step.ldr_w32_high` on the word, for every state. -/
theorem step_ldr_w_clears_upper {m next : MState}
    (fetched : fetch m.memory m.core.pc = some 0xb9400001#32) (h : Step m (.retired next)) :
    (next.core.readX .w64 1).extractLsb' 32 32 = 0#32 :=
  Step.ldr_w32_high fetched decode_b9400001 h

/-- A step at the state of `step_str_x`: the rule `executes` with the rule `strOffset`. The
premise of the rule is the store itself: `store` gives the memory of the outcome. -/
theorem step_accepts_str_x :
    Step ⟨((loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x2000#64).writeX .w64 1
      0x1122334455667788#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x1122334455667788#64).setPC 0x101c#64,
        Image.memory storeRegions
          ((0x2000, [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]) :: storeImage)⟩) :=
  .executes fetch_store_1018 decode_f9000001 (by decide)
    (.strOffset .w64 1 0 0#12 (Image.store_memory_eq_some (by decide))) nofun

/-- A step at the state of `step_str_read_only`: the rule `executes` with the rule
`strOffsetFault`. The premise of the rule is that the store fails; the outcome is
`dataFault`. -/
theorem step_accepts_str_read_only :
    Step ⟨(loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x2800#64, storeMemory⟩
      .dataFault :=
  .executes fetch_store_1018 decode_f9000001 (by decide)
    (.strOffsetFault .w64 1 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- The mistake: a failed store that retires. The store to the region that may only be read
fails, and the rules allow `dataFault` only (`Step.eq_dataFault_of_accessFails`), so no
outcome that retires is allowed, with any next state and any memory. -/
theorem step_str_read_only_rejects_retired (next : MState) :
    ¬ Step ⟨(loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x2800#64, storeMemory⟩
      (.retired next) :=
  fun h => nomatch Step.eq_dataFault_of_accessFails fetch_store_1018 decode_f9000001
    (by decide) nofun
    (by simp only [LoadStoreOp.AccessFails, Spec.accessAddress, aarch64_image]; decide) h

/-- A step at the state of `step_str_execute_only`: the rule `executes` with the rule
`strOffsetFault`. The premise of the rule is that the store fails; the outcome is
`dataFault`. -/
theorem step_accepts_str_execute_only :
    Step ⟨(loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x3000#64, storeMemory⟩
      .dataFault :=
  .executes fetch_store_1018 decode_f9000001 (by decide)
    (.strOffsetFault .w64 1 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- A step at the state of `step_str_past_end`: the rule `executes` with the rule
`strOffsetFault`. The premise of the rule is that the store fails; the outcome is
`dataFault`. -/
theorem step_accepts_str_past_end :
    Step ⟨(loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x200c#64, storeMemory⟩
      .dataFault :=
  .executes fetch_store_1018 decode_f9000001 (by decide)
    (.strOffsetFault .w64 1 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- A step at the state of `step_str_x_wraps`: the rule `executes` with the rule
`strOffsetFault`. The premise of the rule is that the store fails; the outcome is
`dataFault`. -/
theorem step_accepts_str_x_wraps :
    Step ⟨(loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0xFFFFFFFFFFFFFFFC#64, storeMemory⟩
      .dataFault :=
  .executes fetch_store_1018 decode_f9000001 (by decide)
    (.strOffsetFault .w64 1 0 0#12 (by simp only [aarch64_image]; decide)) nofun

/-- A step at the state of `step_str_write_only`: the rule `executes` with the rule
`strOffset`. The premise of the rule is the store itself: `store` gives the memory of the
outcome. -/
theorem step_accepts_str_write_only :
    Step ⟨(loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x3800#64, storeMemory⟩
      (.retired ⟨((loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x3800#64).setPC 0x101c#64,
        Image.memory storeRegions
          ((0x3800, [0x01, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5]) :: storeImage)⟩) :=
  .executes fetch_store_1018 decode_f9000001 (by decide)
    (.strOffset .w64 1 0 0#12 (Image.store_memory_eq_some (by decide))) nofun

/-- A step at the state of `step_str_w`: the rule `executes` with the rule `strOffset`. The
premise of the rule is the store itself: `store` gives the memory of the outcome. -/
theorem step_accepts_str_w :
    Step ⟨((loadCore 0x7ff0#64 0x101c#64).writeX .w64 0 0x2000#64).writeX .w64 1
      0x1122334455667788#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x101c#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x1122334455667788#64).setPC 0x1020#64,
        Image.memory storeRegions
          ((0x2000, [0x88, 0x77, 0x66, 0x55]) :: storeImage)⟩) :=
  .executes fetch_store_101c decode_b9000001 (by decide)
    (.strOffset .w32 1 0 0#12 (Image.store_memory_eq_some (by decide))) nofun

/-- The mistake: a 32-bit store that writes eight bytes. The wrong outcome has the memory
of the 64-bit store, with `88 77 66 55 44 33 22 11` at `0x2000`. The rules give the memory
with `88 77 66 55` there and the four bytes after them as before: by `Step.str_memory` the
memory of a retired outcome is the one `store` gives. The two memories differ in what a
load of eight bytes at `0x2000` gives: `0x88776655_55667788` and `0x11223344_55667788`. -/
theorem step_str_w_rejects_eight_bytes :
    ¬ Step ⟨((loadCore 0x7ff0#64 0x101c#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x1122334455667788#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x101c#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x1122334455667788#64).setPC 0x1020#64,
        Image.memory storeRegions
          ((0x2000, [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]) :: storeImage)⟩) :=
  fun h => absurd (congrArg (load · 0x2000#64 8) (Image.store_memory_eq_some_iff.mp
    (Step.str_memory fetch_store_101c decode_b9000001 h)).2)
    (by simp only [aarch64_image]; decide)

/-- A step at the state of `step_str_w_unaligned`: the rule `executes` with the rule
`strOffset`. The premise of the rule is the store itself: `store` gives the memory of the
outcome. -/
theorem step_accepts_str_w_unaligned :
    Step ⟨((loadCore 0x7ff0#64 0x101c#64).writeX .w64 0 0x2001#64).writeX .w64 1
      0x1122334455667788#64, storeMemory⟩
      (.retired ⟨(((loadCore 0x7ff0#64 0x101c#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0x1122334455667788#64).setPC 0x1020#64,
        Image.memory storeRegions
          ((0x2001, [0x88, 0x77, 0x66, 0x55]) :: storeImage)⟩) :=
  .executes fetch_store_101c decode_b9000001 (by decide)
    (.strOffset .w32 1 0 0#12 (Image.store_memory_eq_some (by decide))) nofun

/-- A step at the state of `step_str_zr`: the rule `executes` with the rule `strOffset`. The
premise of the rule is the store itself: `store` gives the memory of the outcome. -/
theorem step_accepts_str_zr :
    Step ⟨(loadCore 0x7ff0#64 0x1020#64).writeX .w64 0 0x2000#64, storeMemory⟩
      (.retired ⟨((loadCore 0x7ff0#64 0x1020#64).writeX .w64 0 0x2000#64).setPC 0x1024#64,
        Image.memory storeRegions
          ((0x2000, [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]) :: storeImage)⟩) :=
  .executes fetch_store_1020 decode_f900001f (by decide)
    (.strOffset .w64 31 0 0#12 (Image.store_memory_eq_some (by decide))) nofun

/-- A step at the state of `step_str_pre_sp`: the rule `executes` with the rule `strPre`. The
premise of the rule is the store itself: `store` gives the memory of the outcome. -/
theorem step_accepts_str_pre_sp :
    Step ⟨loadCore 0x7ff0#64 0x1024#64, storeMemory⟩
      (.retired ⟨((loadCore 0x7ff0#64 0x1024#64).writeSP .w64 0x7fe0#64).setPC 0x1028#64,
        Image.memory storeRegions
          ((0x7fe0, [0x1e, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5]) :: storeImage)⟩) :=
  .executes fetch_store_1024 decode_f81f0ffe (by decide)
    (.strPre .w64 30 31 0x1f0#9 (Image.store_memory_eq_some (by decide))) (fun _ => by decide)

/-- A step at the word of `step_str_pre_sp_misaligned` with the misaligned stack pointer: the
rule `spMisaligned`. The outcome is `unsupported` with the word. -/
theorem step_accepts_str_pre_sp_misaligned :
    Step ⟨loadCore 0x7ff8#64 0x1024#64, storeMemory⟩
      (.unsupported 0xf81f0ffe#32) :=
  .spMisaligned fetch_store_1024 decode_f81f0ffe rfl (by decide)

/-- A step at `STR X30, [SP, #-16]!` with SP = `0x7fe8`, not a multiple of 16: the rule
`spMisaligned` gives `unsupported` with the word. The address `0x7fd8` of the store lies in
no region; the rule has no premise about the store. -/
theorem step_accepts_str_pre_sp_misaligned_unmapped :
    Step ⟨loadCore 0x7fe8#64 0x1024#64, storeMemory⟩ (.unsupported 0xf81f0ffe#32) :=
  .spMisaligned fetch_store_1024 decode_f81f0ffe rfl (by decide)

/-- The mistake: the store attempted before the stack pointer is checked. The store at
`0x7fd8` would fail, and a model that tried it first would give `dataFault`. The rules give
`unsupported` only. -/
theorem step_str_pre_sp_misaligned_unmapped_rejects_dataFault :
    ¬ Step ⟨loadCore 0x7fe8#64 0x1024#64, storeMemory⟩ .dataFault :=
  fun h => Outcome.noConfusion
    (Step.eq_unsupported_of_sp_misaligned fetch_store_1024 decode_f81f0ffe rfl (by decide) h)

/-- A step at `LDR X30, [SP], #16` on the memory after the store of
`step_accepts_str_pre_sp`, with SP = `0x7fe0` and X30 set to 0 first: the rule `ldrPost`
with the value that was stored. X30 = `0xA5A5A5A5_A5A5A51E`, SP = `0x7ff0`, and the memory
stays the one after the store. The word is fetched from that memory
(`fetch_pushed_1028`). -/
theorem step_accepts_ldr_post_sp_after_store :
    Step ⟨(loadCore 0x7fe0#64 0x1028#64).writeX .w64 30 0x0#64,
        Image.memory storeRegions
          ((0x7fe0, [0x1e, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5]) :: storeImage)⟩
      (.retired ⟨((((loadCore 0x7fe0#64 0x1028#64).writeX .w64 30 0x0#64).writeX .w64 30
        0xA5A5A5A5A5A5A51E#64).writeSP .w64 0x7ff0#64).setPC 0x102c#64,
        Image.memory storeRegions
          ((0x7fe0, [0x1e, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5]) :: storeImage)⟩) :=
  .executes fetch_pushed_1028 decode_f84107fe (by decide)
    (.ldrPost .w64 (value := 0xA5A5A5A5A5A5A51E#64) 30 31 16#9
      (by simp only [aarch64_image]; decide)) (fun _ => by decide)

/-- A step at the state of `step_str_sp_scaled`: the rule `executes` with the rule `strOffset`.
The premise of the rule is the store itself: `store` gives the memory of the outcome. -/
theorem step_accepts_str_sp_scaled :
    Step ⟨loadCore 0x7fe0#64 0x1038#64, storeMemory⟩
      (.retired ⟨(loadCore 0x7fe0#64 0x1038#64).setPC 0x103c#64,
        Image.memory storeRegions
          ((0x7fe8, [0x01, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5]) :: storeImage)⟩) :=
  .executes fetch_store_1038 decode_f90007e1 (by decide)
    (.strOffset .w64 1 31 1#12 (Image.store_memory_eq_some (by decide))) (fun _ => by decide)

end Silmaril.Machine.AArch64.Rel.Examples
