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
for any state. Six whole-step examples use the three small memories of
`Silmaril.Machine.AArch64.Rel.Examples.Defs`. They are evidence for `ExecRel` and `Step`
themselves: no proof here goes through `Instr.exec`, `MState.step`, `ExecRel.iff_exec` or
`Step.iff_step`.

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

Not covered by an example: the shift ROR and a 32-bit shift amount of 32 or more. `decode`
never gives them for these instructions (`decode_addSubShifted_wellFormed`).

## How the expected states are written

By hand. A state written out in this file uses a 64-bit write of a 64-bit literal, never
the model's 32-bit write. So such an example compares what a rule computes, through `X{}`
and `AddWithCarry`, with a value that does not go through the 32-bit write.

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
differs from the wrong one in one observation: the PC, a register or the flags. For a
select, the rule of the branch that is not taken is excluded by its premise.

For a whole step, an accepting example is a rule of `Step` applied to facts that the kernel
has checked: a fact about the example memory (`fetch_1000` and the others of
`Silmaril.Machine.AArch64.Step.Examples.Thms`, or a failed fetch by
`fetch_eq_none_of_misaligned` or `fetch_eq_none_of_not_executable`), and a fact about
`decode` (`Silmaril.Machine.AArch64.Decode.Thms`). For the rule `executes` the last
argument is the accepting example for the instruction: `adds_accepts`,
`csinv_else_accepts` or `ret_accepts`. A rejecting example is proved from the rules of
`Step` read backwards (`Step.eq_fetchFault_of_fetch_none` and the others of
`Silmaril.Machine.AArch64.Rel.Thms`): the outcome of the one rule that fits the state
differs from the wrong one. The last three examples apply a general fact to a fixture
word; they hold for every outcome that retires, so they need no expected state.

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
`retired`. So in no state does RET end with `fetchFault`. -/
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
  .executes fetch_1000 decode_2b010000 (by decide) adds_accepts

/-- The second step. The word at `0x1004` is `0x5a9f3000`, `CSINV W0, W0, WZR, CC`. The
rule `executes` gives what `ExecRel` allows for it in `core1`, which is
`csinv_else_accepts`: W0 = `0xFFFFFFFF` and the PC at `0x1008`. -/
theorem step_accepts_csinv : Step ⟨core1, memory⟩ (.retired ⟨core2, memory⟩) :=
  .executes fetch_1004 decode_5a9f3000 (by decide) csinv_else_accepts

/-- The third step. The word at `0x1008` is `0xd65f03c0`, `RET`. The rule `executes` gives
what `ExecRel` allows for it in `core2`, which is `ret_accepts`: the PC becomes X30 =
`0x4000`, and nothing else changes. -/
theorem step_accepts_ret : Step ⟨core2, memory⟩ (.retired ⟨core2.setPC 0x4000#64, memory⟩) :=
  .executes fetch_1008 decode_d65f03c0 (by decide) ret_accepts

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
    (Step.execRel_of_fetch_decode fetch_1000 decode_2b010000 (by decide) h).adds_inv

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
  .executes fetch_5000 decode_6b01001f (by decide) cmp_accepts

/-- Every outcome the rules allow for a step from `core0` is the one of
`step_accepts_adds`. This excludes an outcome that is wrong in any part: a register, a
flag, the PC, the memory, or the kind of outcome. -/
theorem step_adds_only {o : Outcome} (h : Step ⟨core0, memory⟩ o) :
    o = .retired ⟨core1, memory⟩ :=
  (Step.execRel_of_fetch_decode fetch_1000 decode_2b010000 (by decide) h).adds_inv

/-- The mistake: `decodeRejects` without its premise that the word does not decode. The
word at `0x1000` is `0x2b010000`, and it does decode, to ADDS. So `unsupported` with that
word is not allowed there. -/
theorem step_rejects_unsupported_adds :
    ¬ Step ⟨core0, memory⟩ (.unsupported 0x2b010000#32) :=
  fun h => Outcome.noConfusion
    (Step.execRel_of_fetch_decode fetch_1000 decode_2b010000 (by decide) h).adds_inv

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

end Silmaril.Machine.AArch64.Rel.Examples
