module

public import Silmaril.X86.PureLeaf.Contract.Defs
import Silmaril.X86.Ext.Lemmas
import Silmaril.X86.Ext.SymExec
import Init.Omega

public section

namespace Silmaril.Proofs.X86.PureLeaf

open Silmaril.X86 (Byte Word State MState popWord wordOfBytes?_encodeWords)
open Silmaril.X86.PureLeaf
open Silmaril.X86.Ext
open Silmaril.X86.Decompile (Region)
open Silmaril.X86.MemEvent (extAccesses rmEv)
open Silmaril.Machine.LittleEndian (encodeWords)
open Silmaril.Process (Memory)

private theorem checkOps_sound {code : List Instr} {ops : List Op}
    (h : checkOps code ops = true) : Relates code ops := by
  induction ops generalizing code with
  | nil =>
    have heq : code = [.ret] := of_decide_eq_true (by simpa only [checkOps] using h)
    subst code
    exact .ret
  | cons op rest ih =>
    cases code with
    | nil => simp [checkOps] at h
    | cons i tail =>
      simp only [checkOps, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .next h.1 (ih h.2)

private theorem decode_eq {f : FunctionObject} {code : List Instr}
    (h : f.decode = some code) : decodeAll f.body.length f.body = some code := by
  unfold FunctionObject.decode at h
  split at h
  · exact h
  · cases h

theorem check_relates {f : FunctionObject} {p : Program} (h : check f p = true) :
    ∃ code, decodeAll f.body.length f.body = some code ∧ Relates code p.ops := by
  cases hd : f.decode with
  | none => simp [check, hd] at h
  | some code => exact ⟨code, decode_eq hd, checkOps_sound (by simpa [check, hd] using h)⟩

private theorem checkRegisterOps_sound {ready : Bool} {code : List Instr}
    {ops : List RegisterOp} (h : checkRegisterOps ready code ops = true) :
    RegisterRelates ready code ops := by
  induction ops generalizing ready code with
  | nil =>
    have heq : code = [.ret] := of_decide_eq_true (by simpa only [checkRegisterOps] using h)
    subst code
    exact .ret
  | cons op rest ih =>
    cases code with
    | nil => simp [checkRegisterOps] at h
    | cons i tail =>
      simp only [checkRegisterOps, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .next h.1.1 h.1.2 (ih h.2)

theorem check_registers_relates {f : FunctionObject} {ops : List RegisterOp}
    (h : checkRegisters f ops = true) :
    ∃ code, decodeAll f.body.length f.body = some code ∧ RegisterRelates false code ops := by
  cases hd : f.decode with
  | none => simp [checkRegisters, hd] at h
  | some code =>
    exact ⟨code, decode_eq hd, checkRegisterOps_sound (by simpa [checkRegisters, hd] using h)⟩

private theorem lea_value (arg : Word) (disp : BitVec 32) :
    (arg + disp.signExtend 64).setWidth 32 = arg.setWidth 32 + disp := by
  have low : (disp.signExtend 64).setWidth 32 = disp := by
    apply BitVec.eq_of_getElem_eq
    intro bit h
    rw [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
    simp [h, show bit < 64 by omega, BitVec.getLsbD_eq_getElem]
  rw [BitVec.setWidth_add _ _ (by decide : 32 ≤ 64), low]

@[expose] def CmpReady (known : Bool) (s : State) : Prop :=
  known = true → ∀ c : Cond, (c.eval s.flags).isSome = true

private theorem eval_cmpReady (op : RegisterOp) (known : Bool) (s : State)
    (ready : CmpReady known s) : CmpReady (op.cmpAfter known) (op.eval s) := by
  cases op with
  | cmpImm8 | cmp64Imm8 | cmpReg64 =>
    simp [CmpReady, RegisterOp.cmpAfter, RegisterOp.eval, eval_subFlagsN]
  | zero32 | andMask => simp [CmpReady, RegisterOp.cmpAfter]
  | move32 | copy32 | move64 | leaArg | selectGe32 | moveRax64 | setAeAl | zeroExtendAl =>
    exact ready

private theorem read_rsp (op : RegisterOp) (s : State) : (op.eval s).read .rsp = s.read .rsp := by
  cases op with
  | move32 dst | copy32 dst | move64 dst | zero32 dst | selectGe32 dst =>
    cases dst <;> simp [RegisterOp.eval, WriteReg32.reg]
  | leaArg | andMask | cmpImm8 | cmp64Imm8 | moveRax64 | cmpReg64 | setAeAl | zeroExtendAl =>
    simp [RegisterOp.eval, writeByte, Sz.write]

/-- Each registered form implements its IR effect with one register-only
fallthrough. CMP establishes the flag premise for later selection. -/
theorem stepOp {i : Instr} {op : RegisterOp} {known : Bool}
    (h : i ∈ op.instructions) (allowed : op.allowed known = true)
    (m : MState) (ready : CmpReady known m.core) :
    i ≠ .ret ∧ extAccesses i m.core i.length = [] ∧
      exec i m.core m.memory =
        .ok { op.eval m.core with rip := m.core.rip + BitVec.ofNat 64 i.length } m.memory := by
  cases op with
  | move32 dst val =>
    have hi : i = .movI32 dst.reg val := by simpa [RegisterOp.instructions] using h
    subst i
    exact ⟨by simp, rfl, rfl⟩
  | copy32 dst src =>
    have hi : i = .mov .d (.reg dst.reg) src := by simpa [RegisterOp.instructions] using h
    subst i
    exact ⟨by simp, rfl, rfl⟩
  | move64 dst val =>
    have hi : i = .movabs dst.reg val := by simpa [RegisterOp.instructions] using h
    subst i
    exact ⟨by simp, rfl, rfl⟩
  | leaArg disp =>
    have hi : i = .lea .d .rax (Mem.ofReg .rdi none disp) := by
      simpa [RegisterOp.instructions] using h
    subst i
    refine ⟨by simp, rfl, ?_⟩
    simp [exec, retire, RegisterOp.eval, Sz.write, Mem.addr, Mem.ofReg, Base.value, lea_value]
  | zero32 dst =>
    simp only [RegisterOp.instructions, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      simp [exec, retire, RegisterOp.eval, Sz.write, Sz.read, aluStep, aluStepR,
        readRM, writeRM, AluOp.resultN, AluOp.flagsN, extAccesses, rmEv] <;>
      erw [BitVec.xor_self] <;> simp
  | andMask mask =>
    have hi : i = .aluI8 .d .and (.reg .rax) mask := by
      simpa [RegisterOp.instructions] using h
    subst i
    exact ⟨by simp, rfl, rfl⟩
  | cmpImm8 src imm =>
    have hi : i = .aluI8 .d .cmp (.reg src) imm := by
      simpa [RegisterOp.instructions] using h
    subst i
    exact ⟨by simp, rfl, exec_cmpI8_reg ..⟩
  | cmp64Imm8 src imm =>
    have hi : i = .aluI8 .q .cmp (.reg src) imm := by simpa [RegisterOp.instructions] using h
    subst i
    exact ⟨by simp, rfl, exec_cmpI8_reg ..⟩
  | selectGe32 dst src =>
    have hi : i = .cmov .d .ge dst.reg (.reg src) := by
      simpa [RegisterOp.instructions] using h
    subst i
    have defined := ready (show known = true from allowed) .ge
    refine ⟨by simp, rfl, ?_⟩
    rw [exec_cmov_reg]
    cases hc : Cond.ge.eval m.core.flags with
    | none => simp [hc] at defined
    | some taken => cases taken <;> simp [RegisterOp.eval, hc, Sz.write, Sz.read]
  | moveRax64 value =>
    have hi : i = .movabs .rax value := by simpa [RegisterOp.instructions] using h
    subst i
    exact ⟨by simp, rfl, exec_movabs ..⟩
  | cmpReg64 left right =>
    have hi : i = .alu .q .cmp (.reg left) right := by simpa [RegisterOp.instructions] using h
    subst i
    exact ⟨by simp, rfl, exec_cmp_reg ..⟩
  | setAeAl =>
    have hi : i = .setcc .ae (.reg .rax) := by simpa [RegisterOp.instructions] using h
    subst i
    have defined := ready (show known = true from allowed) .ae
    refine ⟨by simp, rfl, ?_⟩
    cases hc : Cond.ae.eval m.core.flags with
    | none => simp [hc] at defined
    | some taken =>
      simpa [RegisterOp.eval, hc] using exec_setcc_reg m.core m.memory .ae .rax taken hc
  | zeroExtendAl =>
    have hi : i = .movx false .d .b .rax (.reg .rax) := by
      simpa [RegisterOp.instructions] using h
    subst i
    exact ⟨by simp, rfl, exec_movx_reg ..⟩

private def encodings (code : List Instr) : List Byte :=
  (code.map encode).flatten

private theorem fetch_head {base : Nat} {memory : Memory} {i : Instr} {tail : List Byte}
    (mapped : (⟨base, encode i ++ tail⟩ : Region).LoadedIn memory) :
    fetch memory base = .decoded i i.length := by
  rw [fetch_eq_decoded_iff]
  refine ⟨encode i, ?_, decode_encode i⟩
  simpa [Instr.length] using mapped 0 i.length (by simp [Instr.length])

private theorem mapped_tail {base : Nat} {code tail : List Byte} {memory : Memory}
    (h : (⟨base, code ++ tail⟩ : Region).LoadedIn memory) :
    (⟨base + code.length, tail⟩ : Region).LoadedIn memory := by
  intro offset n hfit
  change offset + n ≤ tail.length at hfit
  have span := h (code.length + offset) n (by
    change code.length + offset + n ≤ (code ++ tail).length
    rw [List.length_append]
    omega)
  change memory.fetchBytes (base + (code.length + offset)) n =
    some (((code ++ tail).drop (code.length + offset)).take n) at span
  rw [← List.drop_drop, List.drop_append_length] at span
  simpa [Nat.add_assoc] using span

private theorem eval_with_rip (ops : List RegisterOp) (s : State) (rip : Word) :
    evalRegisterOps ops { s with rip := rip } =
      { evalRegisterOps ops s with rip := rip } := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    change evalRegisterOps ops (op.eval { s with rip := rip }) = _
    have commutes : op.eval { s with rip := rip } = { op.eval s with rip := rip } := by
      cases op <;> rfl
    rw [commutes, ih]
    rfl

private theorem simulate {ready : Bool} {code : List Instr} {ops : List RegisterOp}
    (r : RegisterRelates ready code ops) {base : Nat} {m : MState} {exit : Word}
    (flags : CmpReady ready m.core)
    (fits : base + (encodings code).length < 2 ^ 64)
    (rip : m.core.rip = BitVec.ofNat 64 base)
    (mapped : (⟨base, encodings code⟩ : Region).LoadedIn m.memory)
    (slot : m.memory.readBytes (m.core.read .rsp).toNat 8 = some (encodeWords [exit])) :
    FirstReturn exit (m.core.read .rsp).toNat ops.length m
      (finishRegisters m exit (evalRegisterOps ops m.core)) := by
  induction r generalizing base m with
  | ret =>
    have hr : m.core.rip.toNat = base := by
      rw [rip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hf : fetch m.memory m.core.rip.toNat = .decoded .ret Instr.ret.length := by
      rw [hr]
      exact fetch_head (tail := []) mapped
    refine .ret hf rfl ?_
    change Silmaril.X86.Ext.step exit m = Outcome.returned (finishRegisters m exit m.core)
    simp [Silmaril.X86.Ext.step, hf, finishRegisters, exec, popWord, slot]
  | @next ready i op code ops head allowed tail ih =>
    change base + (encode i ++ encodings code).length < 2 ^ 64 at fits
    change (⟨base, encode i ++ encodings code⟩ : Region).LoadedIn m.memory at mapped
    have hr : m.core.rip.toNat = base := by
      rw [rip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hf : fetch m.memory m.core.rip.toNat = .decoded i i.length := by
      rw [hr]
      exact fetch_head mapped
    obtain ⟨hn, ha, he⟩ := stepOp head allowed m flags
    let v := op.eval m.core
    let next : MState := ⟨{ v with rip := m.core.rip + BitVec.ofNat 64 i.length }, m.memory⟩
    have hs : Silmaril.X86.Ext.step exit m = .retired next := by
      simp [Silmaril.X86.Ext.step, hf, he, hn, next, v]
    have nextFits : base + (encode i).length + (encodings code).length < 2 ^ 64 := by
      simpa [List.length_append, Nat.add_assoc] using fits
    have nextRip : next.core.rip = BitVec.ofNat 64 (base + (encode i).length) := by
      change m.core.rip + BitVec.ofNat 64 i.length = _
      rw [rip, BitVec.ofNat_add, Instr.length]
    have nextRsp : next.core.read .rsp = m.core.read .rsp := read_rsp op m.core
    have nextMem : next.memory = m.memory := rfl
    have run := ih (m := next) (eval_cmpReady op ready m.core flags) nextFits nextRip
      (mapped_tail mapped) (by simpa only [nextRsp, nextMem] using slot)
    have finishEq : finishRegisters next exit (evalRegisterOps ops next.core) =
        finishRegisters m exit (evalRegisterOps ops v) := by
      rw [show next.core = { v with rip := m.core.rip + BitVec.ofNat 64 i.length } from rfl,
        eval_with_rip]
      unfold finishRegisters
      rw [nextRsp, nextMem]
      rfl
    rw [nextRsp, finishEq] at run
    exact .next hf hn rfl ha hs run

private theorem registers_sound {f : FunctionObject} {ops : List RegisterOp} {code : List Instr}
    (decoded : decodeAll f.body.length f.body = some code)
    (related : RegisterRelates false code ops) : RegisterCorrect f ops := by
  intro bias m exit mapped call
  have bytes : f.body = encodings code := decodeAll_eq_flatten _ decoded
  have fits := mapped.fits
  rw [bytes] at fits
  have load : (⟨(f.atBias bias).base, f.body⟩ : Region).LoadedIn m.memory := mapped.loaded
  rw [bytes] at load
  exact simulate related (by simp [CmpReady]) (by omega) mapped.rip load call.returnSlot

theorem check_registers_sound {f : FunctionObject} {ops : List RegisterOp}
    (h : checkRegisters f ops = true) : RegisterCorrect f ops := by
  obtain ⟨_, decoded, related⟩ := check_registers_relates h
  exact registers_sound decoded related

private theorem relates_registers {code : List Instr} {ops : List Op} (r : Relates code ops)
    (ready : Bool) : RegisterRelates ready code (ops.map Op.toRegisterOp) := by
  induction r generalizing ready with
  | ret => exact .ret
  | @next i op code ops head tail ih =>
    refine .next head ?_ (ih (op.toRegisterOp.cmpAfter ready))
    cases op with
    | set init => cases init <;> rfl
    | andMask => rfl

private def install (s : State) (v : Accumulator) : State :=
  { s.write .rax v.rax with flags := v.flags }

private theorem eval_accumulator (ops : List Op) (s : State) (v : Accumulator) :
    evalRegisterOps (ops.map Op.toRegisterOp) (install s v) =
      install s (evalOps ops ((s.read .rdi).setWidth 32) v) := by
  induction ops generalizing v with
  | nil => rfl
  | cons op ops ih =>
    change evalRegisterOps (ops.map Op.toRegisterOp) (op.toRegisterOp.eval (install s v)) =
      install s (evalOps ops ((s.read .rdi).setWidth 32) (op.eval ((s.read .rdi).setWidth 32) v))
    have one : op.toRegisterOp.eval (install s v) =
        install s (op.eval ((s.read .rdi).setWidth 32) v) := by
      cases op with
      | set init =>
        cases init <;> simp [Op.toRegisterOp, Op.eval, Init.eval, RegisterOp.eval, install,
          WriteReg32.reg, State.write, State.read]
      | andMask =>
        simp [Op.toRegisterOp, Op.eval, RegisterOp.eval, install, State.write, State.read]
    rw [one, ih]

theorem check_sound {f : FunctionObject} {p : Program} (h : check f p = true) :
    Correct f p := by
  intro bias m exit mapped call
  obtain ⟨_, decoded, related⟩ := check_relates h
  have run := registers_sound decoded (relates_registers related false) mapped call
  have initial : install m.core ⟨m.core.read .rax, m.core.flags⟩ = m.core := by
    cases m.core
    simp [install, State.read, State.write]
  have eval := eval_accumulator p.ops m.core ⟨m.core.read .rax, m.core.flags⟩
  rw [initial] at eval
  rw [eval, List.length_map] at run
  exact run

private theorem toRuns {exit : Word} {slot n : Nat} {m final : MState}
    (trace : FirstReturn exit slot n m final) :
    ∃ mid, Runs exit n m mid ∧ Silmaril.X86.Ext.step exit mid = .returned final := by
  induction trace with
  | ret _ _ returned => exact ⟨_, Runs.nil _, returned⟩
  | next _ _ _ _ retired _ ih =>
    obtain ⟨mid, run, returned⟩ := ih
    exact ⟨mid, Runs.cons (by simp [stepOpt, retired]) run, returned⟩

theorem firstReturn_returns {exit : Word} {slot n : Nat} {m final : MState}
    (trace : FirstReturn exit slot n m final) : Returns exit m final := by
  obtain ⟨_, run, done⟩ := toRuns trace
  exact Returns.intro run done

private theorem evalOps_rax (ops : List Op) (arg : BitVec 32) {v w : Accumulator}
    (h : v.rax = w.rax) : (evalOps ops arg v).rax = (evalOps ops arg w).rax := by
  induction ops generalizing v w with
  | nil => exact h
  | cons op ops ih =>
    apply ih
    cases op with
    | set init => cases init <;> rfl
    | andMask mask => simp [Op.eval, h]

theorem eval_result (p : Program) (arg : BitVec 32) (flags : Silmaril.X86.Flags) :
    (p.eval arg flags).rax.setWidth 32 = p.result arg := by
  unfold Program.eval Program.result
  apply congrArg (BitVec.setWidth 32)
  apply evalOps_rax
  cases p.first <;> rfl

theorem register_result {f : FunctionObject} {ops : List RegisterOp} {result : State → BitVec 32}
    (correct : RegisterCorrect f ops)
    (value : ∀ s, ((evalRegisterOps ops s).read .rax).setWidth 32 = result s) :
    ResultCorrect f result := by
  intro bias m exit mapped call
  obtain ⟨_, run, done⟩ := toRuns (correct mapped call)
  refine ⟨_, Returns.intro run done, rfl, ?_⟩
  simpa [finishRegisters] using value m.core

theorem observational {f : FunctionObject} {p : Program} (correct : Correct f p) :
    Observational f p := by
  intro bias m exit mapped call
  obtain ⟨_, run, done⟩ := toRuns (correct mapped call)
  refine ⟨p.final m exit, Returns.intro run done, rfl, ?_⟩
  simpa [Program.final, finish, finishRegisters] using
    eval_result p ((m.core.read .rdi).setWidth 32) m.core.flags

end Silmaril.Proofs.X86.PureLeaf
