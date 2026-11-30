module

public import Silmaril.X86.PureLeaf.Contract.Defs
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

theorem check_relates {f : FunctionObject} {p : Program} (h : check f p = true) :
    ∃ code, decodeAll f.body.length f.body = some code ∧ Relates code p.ops := by
  unfold check at h
  split at h
  · cases hd : decodeAll f.body.length f.body with
    | none => simp [hd] at h
    | some code => exact ⟨code, rfl, checkOps_sound (by simpa only [hd] using h)⟩
  · cases h

private def project (s : State) : Accumulator := ⟨s.read .rax, s.flags⟩

private def advance (m : MState) (next : Word) (v : Accumulator) : MState :=
  ⟨{ m.core.write .rax v.rax with rip := next, flags := v.flags }, m.memory⟩

private theorem lea_value (arg : Word) (disp : BitVec 32) :
    (arg + disp.signExtend 64).setWidth 32 = arg.setWidth 32 + disp := by
  have low : (disp.signExtend 64).setWidth 32 = disp := by
    apply BitVec.eq_of_getElem_eq
    intro bit h
    rw [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
    simp [h, show bit < 64 by omega, BitVec.getLsbD_eq_getElem]
  rw [BitVec.setWidth_add _ _ (by decide : 32 ≤ 64), low]

/-- The simulation for one accepted operation. The next address and flags
come from the real instruction semantics. -/
private theorem stepOp {i : Instr} {op : Op} (h : i ∈ op.instructions) (m : MState) :
    i ≠ .ret ∧ extAccesses i m.core i.length = [] ∧
      exec i m.core m.memory =
        .ok (advance m (m.core.rip + BitVec.ofNat 64 i.length)
          (op.eval ((m.core.read .rdi).setWidth 32) (project m.core))).core m.memory := by
  cases op with
  | set init =>
    cases init with
    | constant val =>
      have hi : i = .movI32 .rax val := by simpa [Op.instructions] using h
      subst i
      exact ⟨by simp, rfl, rfl⟩
    | addArg disp =>
      have hi : i = .lea .d .rax (Mem.ofReg .rdi none disp) := by simpa [Op.instructions] using h
      subst i
      refine ⟨by simp, rfl, ?_⟩
      simp [exec, retire, advance, Op.eval, Init.eval, Sz.write, Mem.addr, Mem.ofReg,
        Base.value, lea_value, project]
    | zeroWithFlags =>
      simp only [Op.instructions, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;>
        simp [exec, retire, advance, Op.eval, Init.eval, Sz.write, Sz.read, aluStep, aluStepR,
          readRM, writeRM, AluOp.resultN, AluOp.flagsN, extAccesses, rmEv] <;>
        erw [BitVec.xor_self] <;> simp
  | andMask mask =>
    have hi : i = .aluI8 .d .and (.reg .rax) mask := by simpa [Op.instructions] using h
    subst i
    exact ⟨by simp, rfl, rfl⟩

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

private theorem finish_current (m : MState) (exit : Word) :
    finish m exit (project m.core) =
      ⟨{ m.core.write .rsp (m.core.read .rsp + 8#64) with rip := exit }, m.memory⟩ := by
  cases m
  simp [finish, project, State.write, State.read]

private theorem finish_advance (m : MState) (exit next : Word) (v w : Accumulator) :
    finish (advance m next v) exit w = finish m exit w := by
  cases m
  simp [finish, advance, State.write, State.read]

private theorem simulate {code : List Instr} {ops : List Op} (r : Relates code ops)
    {base : Nat} {m : MState} {exit : Word}
    (fits : base + (encodings code).length < 2 ^ 64)
    (rip : m.core.rip = BitVec.ofNat 64 base)
    (mapped : (⟨base, encodings code⟩ : Region).LoadedIn m.memory)
    (slot : m.memory.readBytes (m.core.read .rsp).toNat 8 = some (encodeWords [exit])) :
    FirstReturn exit (m.core.read .rsp).toNat ops.length m
      (finish m exit (evalOps ops ((m.core.read .rdi).setWidth 32) (project m.core))) := by
  induction r generalizing base m with
  | ret =>
    have hr : m.core.rip.toNat = base := by
      rw [rip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hf : fetch m.memory m.core.rip.toNat = .decoded .ret Instr.ret.length := by
      rw [hr]
      exact fetch_head (tail := []) mapped
    refine .ret hf rfl ?_
    change Silmaril.X86.Ext.step exit m = Outcome.returned (finish m exit (project m.core))
    simp [Silmaril.X86.Ext.step, hf, finish_current, exec, popWord, slot]
  | @next i op code ops head tail ih =>
    change base + (encode i ++ encodings code).length < 2 ^ 64 at fits
    change (⟨base, encode i ++ encodings code⟩ : Region).LoadedIn m.memory at mapped
    have hr : m.core.rip.toNat = base := by
      rw [rip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hf : fetch m.memory m.core.rip.toNat = .decoded i i.length := by
      rw [hr]
      exact fetch_head mapped
    obtain ⟨hn, ha, he⟩ := stepOp head m
    let v := op.eval ((m.core.read .rdi).setWidth 32) (project m.core)
    let next := advance m (m.core.rip + BitVec.ofNat 64 i.length) v
    have hs : Silmaril.X86.Ext.step exit m = .retired next := by
      simp [Silmaril.X86.Ext.step, hf, he, hn, next, advance, v]
    have nextFits : base + (encode i).length + (encodings code).length < 2 ^ 64 := by
      simpa [List.length_append, Nat.add_assoc] using fits
    have nextRip : next.core.rip = BitVec.ofNat 64 (base + (encode i).length) := by
      change m.core.rip + BitVec.ofNat 64 i.length = _
      rw [rip, BitVec.ofNat_add, Instr.length]
    have nextRsp : next.core.read .rsp = m.core.read .rsp := by simp [next, advance]
    have nextArg : next.core.read .rdi = m.core.read .rdi := by simp [next, advance]
    have nextAcc : project next.core = v := by
      cases hv : v
      simp [project, next, advance, hv]
    have nextMem : next.memory = m.memory := rfl
    have run := ih (m := next) nextFits nextRip (mapped_tail mapped)
      (by simpa only [nextRsp, nextMem] using slot)
    rw [nextRsp, nextArg, nextAcc, finish_advance] at run
    exact .next hf hn rfl ha hs run

theorem check_sound {f : FunctionObject} {p : Program} (h : check f p = true) :
    Correct f p := by
  intro bias m exit mapped call
  obtain ⟨code, decoded, related⟩ := check_relates h
  have bytes : f.body = encodings code := decodeAll_eq_flatten _ decoded
  have fits := mapped.fits
  rw [bytes] at fits
  have load : (⟨(f.atBias bias).base, f.body⟩ : Region).LoadedIn m.memory := mapped.loaded
  rw [bytes] at load
  exact simulate related (by omega) mapped.rip load call.returnSlot

private theorem toRuns {exit : Word} {slot n : Nat} {m final : MState}
    (trace : FirstReturn exit slot n m final) :
    ∃ mid, Runs exit n m mid ∧ Silmaril.X86.Ext.step exit mid = .returned final := by
  induction trace with
  | ret _ _ returned => exact ⟨_, Runs.nil _, returned⟩
  | next _ _ _ _ retired _ ih =>
    obtain ⟨mid, run, returned⟩ := ih
    exact ⟨mid, Runs.cons (by simp [stepOpt, retired]) run, returned⟩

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

theorem observational {f : FunctionObject} {p : Program} (correct : Correct f p) :
    Observational f p := by
  intro bias m exit mapped call
  obtain ⟨_, run, done⟩ := toRuns (correct mapped call)
  refine ⟨p.final m exit, Returns.intro run done, rfl, ?_⟩
  let v := p.eval ((m.core.read .rdi).setWidth 32) m.core.flags
  change (((m.core.write .rax v.rax).write .rsp (m.core.read .rsp + 8#64)).read .rax).setWidth 32 =
    p.result ((m.core.read .rdi).setWidth 32)
  rw [State.read_write_other _ _ _ _ (by decide), State.read_write_same]
  exact eval_result p ((m.core.read .rdi).setWidth 32) m.core.flags

end Silmaril.Proofs.X86.PureLeaf
