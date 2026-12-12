module

public import Silmaril.Machine.AArch64.Rel.Defs
public import Silmaril.Machine.AArch64.State.Thms
public import Silmaril.Machine.AArch64.Step.Thms

/-!
# AArch64 execute, written as rules: proofs of agreement with the runner

The two halves of `ExecRel.iff_exec` for `Silmaril.Machine.AArch64.Rel.Thms`, and eight
proofs from the rules alone.

* `exec_eq_of_execRel`: an outcome the rules allow is the outcome of `Instr.exec`. By cases
  on the rule. An add or subtract rule is one rewrite with the equation for `Instr.exec`
  and `addWithCarry_eq_spec_of_pos`; a select rule is `condHolds_eq_spec` and the premise
  of the rule; a B.cond rule is the same, and the rule for a taken branch also needs
  `branchOffset_eq_spec`; the ORR rule, the NOP rule and the BRK rule are the equation for
  `Instr.exec` itself. The ADD (immediate) rule is one rewrite with `Instr.exec_addImm`,
  `addWithCarry_eq_spec_of_pos` and `addSubImmValue_eq_spec`. A CBZ or CBNZ rule is its
  premise, carried from the number to the bits by `isZero_iff`, and `branchOffset_eq_spec`
  where the branch is taken. The MOVZ rule is `moveWideValue_eq_spec`. An LDRB rule is its
  premise about the load, given to the conditional equation for `Instr.exec`
  (`Instr.exec_ldrb_offset_of_load`, `…_of_fault` and the four others), with the two
  bridges for LDRB: the offset (`BitVec.ofNat_toNat` for `imm12`; for `imm9` the two forms
  are equal by definition) and the extended byte (`zeroExtend_byte_eq`). An LDR or STR rule
  is its premise about the load or the store, carried to the runner's form by the bridges
  of the access (`loadWidth_eq`, `storeWidth_eq`) and, for the unsigned offset, of the
  scaled offset (`ldr_offset_eq_spec`, `str_offset_eq_spec`), and given to the conditional
  equation for `Instr.exec` (`Instr.exec_ldr_offset_of_load`,
  `Instr.exec_str_offset_of_store` and the ten others).
* `execRel_exec`: the outcome of `Instr.exec` is allowed by a rule. By cases on the
  instruction, then on `op` and `setFlags`, on the value of the condition, on whether the
  register is zero, or on the load or store instruction, on its form and on whether the
  access succeeds. For LDR and STR the equation for `Instr.exec` is rewritten with the
  bridges first, and the cases are those of the access in the form of the rule.
* `execRel_dataFault_inv`, `execRel_dataFault_iff`, `execRel_eq_dataFault_of_accessFails`,
  `execRel_ldrb_high`, `execRel_ldr_w32_high`, `execRel_str_frame`, `execRel_trapped_inv`,
  `execRel_addImm_w32_high`: eight facts for `Silmaril.Machine.AArch64.Rel.Thms` that are
  proved from the rules, by cases, and use neither `Instr.exec` nor the two theorems above.

No arithmetic is proved here. The flag formulas and the condition table are compared in
`Silmaril.Machine.AArch64.Flags.Thms`, and the two forms of the branch offset, of the MOVZ
value, of the offsets and the access of the loads and stores, of the ADD immediate and of
the zero test in `Silmaril.Machine.AArch64.Step.Thms`. `addWithCarry_eq_spec_of_pos` needs
a width greater than zero; both data sizes, 32 and 64 bits, are.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Rel

open Silmaril.Machine.AArch64

/-- If the rules allow the outcome `o` for `instr` in `m`, then `Instr.exec` gives `o`. -/
theorem exec_eq_of_execRel {instr : Instr} {m : MState} {o : Outcome}
    (h : ExecRel instr m o) : instr.exec m = o := by
  cases h with
  | ret => rfl
  | add m w =>
    rw [Instr.exec_add, addWithCarry_eq_spec_of_pos (by cases w <;> decide : 0 < w.bits)]
  | adds m w =>
    rw [Instr.exec_adds, addWithCarry_eq_spec_of_pos (by cases w <;> decide : 0 < w.bits)]
  | sub m w =>
    rw [Instr.exec_sub, addWithCarry_eq_spec_of_pos (by cases w <;> decide : 0 < w.bits)]
  | subs m w =>
    rw [Instr.exec_subs, addWithCarry_eq_spec_of_pos (by cases w <;> decide : 0 < w.bits)]
  | cselHolds _ _ _ _ holds => rw [Instr.exec_csel, condHolds_eq_spec, holds]; rfl
  | cselElse _ _ _ _ fails => rw [Instr.exec_csel, condHolds_eq_spec, fails]; rfl
  | csinvHolds _ _ _ _ holds => rw [Instr.exec_csinv, condHolds_eq_spec, holds]; rfl
  | csinvElse _ _ _ _ fails => rw [Instr.exec_csinv, condHolds_eq_spec, fails]; rfl
  | orr => rfl
  | bCondTaken _ holds =>
    rw [Instr.exec_bCond, condHolds_eq_spec, holds, branchOffset_eq_spec]; rfl
  | bCondNotTaken _ fails => rw [Instr.exec_bCond, condHolds_eq_spec, fails]; rfl
  | cbzTaken w rt imm19 zero =>
    rw [Instr.exec_cbz, ite_eq_left ((isZero_iff _).mpr zero), branchOffset_eq_spec]
  | cbzNotTaken w rt imm19 nonzero =>
    rw [Instr.exec_cbz, ite_eq_right (fun h => nonzero ((isZero_iff _).mp h))]
  | cbnzTaken w rt imm19 nonzero =>
    have h : (m.core.readX w rt == 0#w.bits) = false :=
      Bool.eq_false_iff.mpr fun h => nonzero ((isZero_iff _).mp h)
    rw [Instr.exec_cbnz, h, branchOffset_eq_spec]
    rfl
  | cbnzNotTaken w rt imm19 zero =>
    rw [Instr.exec_cbnz, (isZero_iff _).mpr zero]
    rfl
  | movz m w rd imm16 hw => rw [Instr.exec_movz, moveWideValue_eq_spec]
  | nop => rfl
  | ldrbOffset rt rn imm12 loaded =>
    rw [BitVec.ofNat_toNat] at loaded
    rw [Instr.exec_ldrb_offset_of_load m loaded, zeroExtend_byte_eq]
  | ldrbOffsetFault rt rn imm12 failed =>
    rw [BitVec.ofNat_toNat] at failed
    exact Instr.exec_ldrb_offset_of_fault m failed
  | ldrbPre rt rn imm9 loaded =>
    rw [Instr.exec_ldrb_pre_of_load m loaded, zeroExtend_byte_eq]; rfl
  | ldrbPreFault rt rn imm9 failed => exact Instr.exec_ldrb_pre_of_fault m failed
  | ldrbPost rt rn imm9 loaded =>
    rw [Instr.exec_ldrb_post_of_load m loaded, zeroExtend_byte_eq]; rfl
  | ldrbPostFault rt rn imm9 failed => exact Instr.exec_ldrb_post_of_fault m failed
  | brk => rfl
  | addImm m w rd rn imm12 shift12 =>
    rw [Instr.exec_addImm, addWithCarry_eq_spec_of_pos (by cases w <;> decide : 0 < w.bits),
      addSubImmValue_eq_spec]
  | ldrOffset w rt rn imm12 loaded =>
    rw [← ldr_offset_eq_spec] at loaded
    rw [Instr.exec_ldr_offset_of_load m (by rw [loadWidth_eq, loaded]; rfl)]
  | ldrOffsetFault w rt rn imm12 failed =>
    rw [← ldr_offset_eq_spec] at failed
    exact Instr.exec_ldr_offset_of_fault m (by rw [loadWidth_eq, failed]; rfl)
  | ldrPre w rt rn imm9 loaded =>
    rw [Instr.exec_ldr_pre_of_load m (by rw [loadWidth_eq]; exact congrArg _ loaded)]; rfl
  | ldrPreFault w rt rn imm9 failed =>
    exact Instr.exec_ldr_pre_of_fault m (by rw [loadWidth_eq]; exact congrArg _ failed)
  | ldrPost w rt rn imm9 loaded =>
    rw [Instr.exec_ldr_post_of_load m (by rw [loadWidth_eq, loaded]; rfl)]; rfl
  | ldrPostFault w rt rn imm9 failed =>
    exact Instr.exec_ldr_post_of_fault m (by rw [loadWidth_eq, failed]; rfl)
  | strOffset w rt rn imm12 stored =>
    rw [← str_offset_eq_spec, ← storeWidth_eq] at stored
    exact Instr.exec_str_offset_of_store m stored
  | strOffsetFault w rt rn imm12 failed =>
    rw [← str_offset_eq_spec, ← storeWidth_eq] at failed
    exact Instr.exec_str_offset_of_fault m failed
  | strPre w rt rn imm9 stored =>
    rw [← storeWidth_eq] at stored
    exact Instr.exec_str_pre_of_store m stored
  | strPreFault w rt rn imm9 failed =>
    rw [← storeWidth_eq] at failed
    exact Instr.exec_str_pre_of_fault m failed
  | strPost w rt rn imm9 stored =>
    rw [← storeWidth_eq] at stored
    exact Instr.exec_str_post_of_store m stored
  | strPostFault w rt rn imm9 failed =>
    rw [← storeWidth_eq] at failed
    exact Instr.exec_str_post_of_fault m failed

/-- The outcome of `Instr.exec` is allowed by a rule, for every instruction and state. -/
theorem execRel_exec (instr : Instr) (m : MState) : ExecRel instr m (instr.exec m) := by
  cases instr with
  | addSubShifted w op setFlags rd rn rm shift amount =>
    have pos : 0 < w.bits := by cases w <;> decide
    cases op <;> cases setFlags
    · rw [Instr.exec_add, addWithCarry_eq_spec_of_pos pos]
      exact .add m w rd rn rm shift amount
    · rw [Instr.exec_adds, addWithCarry_eq_spec_of_pos pos]
      exact .adds m w rd rn rm shift amount
    · rw [Instr.exec_sub, addWithCarry_eq_spec_of_pos pos]
      exact .sub m w rd rn rm shift amount
    · rw [Instr.exec_subs, addWithCarry_eq_spec_of_pos pos]
      exact .subs m w rd rn rm shift amount
  | condSelect w op rd rn rm cond =>
    cases h : Spec.condHolds cond m.core.nzcv <;> cases op
    · rw [Instr.exec_csel, condHolds_eq_spec, h]
      exact .cselElse w rd rn rm h
    · rw [Instr.exec_csinv, condHolds_eq_spec, h]
      exact .csinvElse w rd rn rm h
    · rw [Instr.exec_csel, condHolds_eq_spec, h]
      exact .cselHolds w rd rn rm h
    · rw [Instr.exec_csinv, condHolds_eq_spec, h]
      exact .csinvHolds w rd rn rm h
  | logicalShifted w op rd rn rm shift amount =>
    cases op
    exact .orr m w rd rn rm shift amount
  | bCond cond imm19 =>
    cases h : Spec.condHolds cond m.core.nzcv
    · rw [Instr.exec_bCond, condHolds_eq_spec, h]
      exact .bCondNotTaken imm19 h
    · rw [Instr.exec_bCond, condHolds_eq_spec, h, branchOffset_eq_spec]
      exact .bCondTaken imm19 h
  | ret rn => exact .ret m rn
  | compareBranch w op rt imm19 =>
    by_cases zero : (m.core.readX w rt).toNat = 0 <;> cases op
    · rw [Instr.exec_cbz, ite_eq_left ((isZero_iff _).mpr zero), branchOffset_eq_spec]
      exact .cbzTaken w rt imm19 zero
    · rw [Instr.exec_cbnz, (isZero_iff _).mpr zero]
      exact .cbnzNotTaken w rt imm19 zero
    · rw [Instr.exec_cbz, ite_eq_right (fun h => zero ((isZero_iff _).mp h))]
      exact .cbzNotTaken w rt imm19 zero
    · rw [Instr.exec_cbnz,
        Bool.eq_false_iff.mpr fun h => zero ((isZero_iff _).mp h), branchOffset_eq_spec]
      exact .cbnzTaken w rt imm19 zero
  | moveWide w op rd imm16 hw =>
    cases op
    rw [Instr.exec_movz, moveWideValue_eq_spec]
    exact .movz m w rd imm16 hw
  | nop => exact .nop m
  | loadStoreImm op rt rn index =>
    cases op with
    | ldrb =>
      cases index with
      | unsignedOffset imm12 =>
        cases loaded : loadByte m.memory (m.core.readXSP .w64 rn + imm12.setWidth 64) with
        | none =>
          rw [Instr.exec_ldrb_offset_of_fault m loaded]
          exact .ldrbOffsetFault rt rn imm12 (by rw [BitVec.ofNat_toNat]; exact loaded)
        | some byte =>
          rw [Instr.exec_ldrb_offset_of_load m loaded, zeroExtend_byte_eq]
          exact .ldrbOffset rt rn imm12 (by rw [BitVec.ofNat_toNat]; exact loaded)
      | preIndex imm9 =>
        cases loaded : loadByte m.memory (m.core.readXSP .w64 rn + imm9.signExtend 64) with
        | none =>
          rw [Instr.exec_ldrb_pre_of_fault m loaded]
          exact .ldrbPreFault rt rn imm9 loaded
        | some byte =>
          rw [Instr.exec_ldrb_pre_of_load m loaded, zeroExtend_byte_eq]
          exact .ldrbPre rt rn imm9 loaded
      | postIndex imm9 =>
        cases loaded : loadByte m.memory (m.core.readXSP .w64 rn) with
        | none =>
          rw [Instr.exec_ldrb_post_of_fault m loaded]
          exact .ldrbPostFault rt rn imm9 loaded
        | some byte =>
          rw [Instr.exec_ldrb_post_of_load m loaded, zeroExtend_byte_eq]
          exact .ldrbPost rt rn imm9 loaded
    | ldr w =>
      cases index with
      | unsignedOffset imm12 =>
        rw [Instr.exec_ldr_offset, loadWidth_eq, ldr_offset_eq_spec]
        cases loaded : load m.memory
            (m.core.readXSP .w64 rn + BitVec.ofNat 64 (w.bits / 8 * imm12.toNat))
            (w.bits / 8) with
        | none => exact .ldrOffsetFault w rt rn imm12 loaded
        | some value => exact .ldrOffset w rt rn imm12 loaded
      | preIndex imm9 =>
        rw [Instr.exec_ldr_pre, loadWidth_eq]
        cases loaded : load m.memory (m.core.readXSP .w64 rn + imm9.signExtend 64)
            (w.bits / 8) with
        | none => exact .ldrPreFault w rt rn imm9 loaded
        | some value => exact .ldrPre w rt rn imm9 loaded
      | postIndex imm9 =>
        rw [Instr.exec_ldr_post, loadWidth_eq]
        cases loaded : load m.memory (m.core.readXSP .w64 rn) (w.bits / 8) with
        | none => exact .ldrPostFault w rt rn imm9 loaded
        | some value => exact .ldrPost w rt rn imm9 loaded
    | str w =>
      cases index with
      | unsignedOffset imm12 =>
        rw [Instr.exec_str_offset, storeWidth_eq, str_offset_eq_spec]
        cases stored : store m.memory
            (m.core.readXSP .w64 rn + BitVec.ofNat 64 (w.bits / 8 * imm12.toNat)) (w.bits / 8)
            (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) with
        | none => exact .strOffsetFault w rt rn imm12 stored
        | some memory' => exact .strOffset w rt rn imm12 stored
      | preIndex imm9 =>
        rw [Instr.exec_str_pre, storeWidth_eq]
        cases stored : store m.memory (m.core.readXSP .w64 rn + imm9.signExtend 64)
            (w.bits / 8) (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) with
        | none => exact .strPreFault w rt rn imm9 stored
        | some memory' => exact .strPre w rt rn imm9 stored
      | postIndex imm9 =>
        rw [Instr.exec_str_post, storeWidth_eq]
        cases stored : store m.memory (m.core.readXSP .w64 rn) (w.bits / 8)
            (BitVec.ofNat (8 * (w.bits / 8)) (m.core.readX w rt).toNat) with
        | none => exact .strPostFault w rt rn imm9 stored
        | some memory' => exact .strPost w rt rn imm9 stored
  | brk imm16 => exact .brk m imm16
  | addSubImm w op rd rn imm12 shift12 =>
    cases op
    rw [Instr.exec_addImm, addWithCarry_eq_spec_of_pos (by cases w <;> decide : 0 < w.bits),
      addSubImmValue_eq_spec]
    exact .addImm m w rd rn imm12 shift12

/-! ## From the rules alone -/

/-- `dataFault` comes only from a load or a store whose access fails: the nine rules that
end in `dataFault` are the `…Fault` rules of LDRB, LDR and STR, and the premise of each is
that the access at the address of its form fails (`LoadStoreOp.AccessFails`). For LDRB the
byte count in `Spec.indexOffset` is 1, and `1 * imm12` is `imm12`. -/
theorem execRel_dataFault_inv {instr : Instr} {m : MState} (h : ExecRel instr m .dataFault) :
    ∃ op rt rn index, instr = .loadStoreImm op rt rn index ∧ op.AccessFails m rt rn index := by
  generalize ho : Outcome.dataFault = o at h
  cases h <;> cases ho
  all_goals
    rename_i failed
    exact ⟨_, _, _, _, rfl, by
      simpa [LoadStoreOp.AccessFails, Spec.accessAddress, Spec.indexOffset] using failed⟩

/-- The rules allow `dataFault` for a load or a store exactly when its access fails. From
left to right it is `execRel_dataFault_inv`. From right to left, by cases on the
instruction and on the form: the hypothesis is the premise of the `…Fault` rule. -/
theorem execRel_dataFault_iff {m : MState} {op : LoadStoreOp} {rt rn : Reg}
    {index : IndexMode} :
    ExecRel (.loadStoreImm op rt rn index) m .dataFault ↔ op.AccessFails m rt rn index := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, eq, failed⟩ := execRel_dataFault_inv h
    cases eq
    exact failed
  · intro failed
    cases op <;> cases index <;>
      simp only [LoadStoreOp.AccessFails, Spec.accessAddress, Spec.indexOffset,
        Nat.one_mul] at failed
    · exact .ldrbOffsetFault _ _ _ failed
    · exact .ldrbPreFault _ _ _ failed
    · exact .ldrbPostFault _ _ _ failed
    · exact .ldrOffsetFault _ _ _ _ failed
    · exact .ldrPreFault _ _ _ _ failed
    · exact .ldrPostFault _ _ _ _ failed
    · exact .strOffsetFault _ _ _ _ failed
    · exact .strPreFault _ _ _ _ failed
    · exact .strPostFault _ _ _ _ failed

/-- If the access of a load or a store fails, the only outcome the rules allow is
`dataFault`, for every instruction, form and register `rt`. By cases on the rule: a
`…Fault` rule gives `dataFault`, and the premise of a rule that retires contradicts the
hypothesis. -/
theorem execRel_eq_dataFault_of_accessFails {m : MState} {o : Outcome} {op : LoadStoreOp}
    {rt rn : Reg} {index : IndexMode} (failed : op.AccessFails m rt rn index)
    (h : ExecRel (.loadStoreImm op rt rn index) m o) : o = .dataFault := by
  cases h <;>
    simp only [LoadStoreOp.AccessFails, Spec.accessAddress, Spec.indexOffset,
      Nat.one_mul] at failed <;>
    first
      | rfl
      | (rename_i ok; exact nomatch failed.symm.trans ok)

/-- After an LDRB whose target is not its base, bits 63:8 of the target register are zero.
The byte, as a 32-bit number below 256, is written with a 32-bit write, which clears bits
63:32; the writeback does not touch a register other than the base. With register 31 as
the target nothing is written, and the read of register 31 is zero. -/
theorem execRel_ldrb_high {m next : MState} {rt rn : Reg} {index : IndexMode}
    (distinct : rt ≠ rn) (h : ExecRel (.loadStoreImm .ldrb rt rn index) m (.retired next)) :
    (next.core.readX .w64 rt).extractLsb' 8 56 = 0#56 := by
  have key : ∀ (s : State) (byte : BitVec 8),
      ((s.writeX .w32 rt (BitVec.ofNat 32 byte.toNat)).readX .w64 rt).extractLsb' 8 56 =
        0#56 := by
    intro s byte
    by_cases h31 : rt = 31#5
    · subst h31; simp
    · rw [State.readX_writeX_w32 s h31]
      revert byte
      decide
  generalize ho : Outcome.retired next = o at h
  cases h <;> cases ho
  · simpa using key _ _
  · simpa [State.readX_writeXSP_other _ distinct] using key _ _
  · simpa [State.readX_writeXSP_other _ distinct] using key _ _

/-- After a 32-bit LDR, bits 63:32 of the target register are zero, in each of three
cases. Without writeback the value is the last thing written. With writeback and a target
that is not the base, the writeback does not touch the target. With register 31 as the
target nothing is written to an X register, and the read of register 31 is zero. The case
left out is writeback with `rt = rn ≠ 31`, where the base, written second, replaces the
value. -/
theorem execRel_ldr_w32_high {m next : MState} {rt rn : Reg} {index : IndexMode}
    (ok : (∃ imm12, index = .unsignedOffset imm12) ∨ rt ≠ rn ∨ rt = 31#5)
    (h : ExecRel (.loadStoreImm (.ldr .w32) rt rn index) m (.retired next)) :
    (next.core.readX .w64 rt).extractLsb' 32 32 = 0#32 := by
  have zr : ∀ s : State, (s.readX .w64 31#5).extractLsb' 32 32 = 0#32 := fun s => by simp
  generalize ho : Outcome.retired next = o at h
  cases h <;> cases ho
  · exact State.writeX_w32_high _ _ _
  all_goals
    rcases ok with ⟨_, e⟩ | distinct | rfl
    · cases e
    · simpa [State.readX_writeXSP_other _ distinct] using State.writeX_w32_high _ _ _
    · exact zr _

/-- A STR that retires changes no flag, advances the PC by 4, and leaves every register
but its base as it was, in each of its three forms. The base is written by the writeback
of pre-index and post-index. -/
theorem execRel_str_frame {m next : MState} {w : Width} {rt rn : Reg} {index : IndexMode}
    (h : ExecRel (.loadStoreImm (.str w) rt rn index) m (.retired next)) :
    next.core.nzcv = m.core.nzcv ∧ next.core.pc = m.core.pc + 4 ∧
      ∀ r, r ≠ rn → next.core.readX .w64 r = m.core.readX .w64 r := by
  generalize ho : Outcome.retired next = o at h
  cases h <;> cases ho
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · exact ⟨by simp, by simp, fun r ne => by simp [State.readX_writeXSP_other _ ne]⟩
  · exact ⟨by simp, by simp, fun r ne => by simp [State.readX_writeXSP_other _ ne]⟩

/-- `trapped` comes only from BRK, with its own immediate: the one rule that ends in
`trapped` is `brk`, and its outcome carries the immediate of the instruction. -/
theorem execRel_trapped_inv {instr : Instr} {m : MState} {imm : BitVec 16}
    (h : ExecRel instr m (.trapped imm)) : instr = .brk imm := by
  generalize ho : Outcome.trapped imm = o at h
  cases h <;> cases ho
  rfl

/-- After a 32-bit ADD (immediate), bits 63:32 of the destination are zero, read with 31 as
the stack pointer. With `rd = 31` the destination is the stack pointer, written with
`SP{64}() = ZeroExtend{64}(result)`; otherwise it is a register, written with `X{32}`. -/
theorem execRel_addImm_w32_high {m next : MState} {aop : AddSubImmOp} {rd rn : Reg}
    {imm12 : BitVec 12} {shift12 : Bool}
    (h : ExecRel (.addSubImm .w32 aop rd rn imm12 shift12) m (.retired next)) :
    (next.core.readXSP .w64 rd).extractLsb' 32 32 = 0#32 := by
  cases h
  by_cases h31 : rd = 31#5
  · subst h31
    simp [State.readSP, State.writeSP]
  · simp [h31]

end Silmaril.Proofs.Machine.AArch64.Rel
