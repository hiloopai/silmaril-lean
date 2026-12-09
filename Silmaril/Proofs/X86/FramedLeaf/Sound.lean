module

public import Silmaril.X86.FramedLeaf.Contract.Defs
import Silmaril.X86.PureLeaf.Thms
import Silmaril.X86.Ext.Lemmas
import Silmaril.X86.Ext.SymExec
import Init.Omega

public section

namespace Silmaril.Proofs.X86.FramedLeaf

open Silmaril.X86 (Byte Word State MState popWord pushWord popWord_of_readBytes
  pushWord_eq_some pushWord_readBytes pushWord_writesOnly)
open Silmaril.X86.FramedLeaf
open Silmaril.X86.PureLeaf (FunctionObject RegisterOp CallReady FirstReturn evalRegisterOps
  evalRegisterOps_with_rip)
open Silmaril.X86.Ext
open Silmaril.X86.Decompile (Region)
open Silmaril.X86.MemEvent (Event extAccesses popEv)
open Silmaril.Machine.LittleEndian (encodeWords)
open Silmaril.Process (Memory)

/-! ## Checker -/

private theorem checkBody_sound {ready : Bool} {code : List Instr} {ops : List RegisterOp}
    (h : checkBody ready code ops = true) : BodyRelates ready code ops := by
  induction ops generalizing ready code with
  | nil =>
    have heq : code = epilogue := of_decide_eq_true (by simpa only [checkBody] using h)
    subst code
    exact .done
  | cons op rest ih =>
    cases code with
    | nil => simp [checkBody] at h
    | cons i tail =>
      simp only [checkBody, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .next h.1.1 h.1.2 (ih h.2)

private theorem decode_eq {f : FunctionObject} {code : List Instr}
    (h : f.decode = some code) : decodeAll f.body.length f.body = some code := by
  unfold FunctionObject.decode at h
  split at h
  · exact h
  · cases h

theorem check_relates {f : FunctionObject} {ops : List RegisterOp} (h : check f ops = true) :
    ∃ code, decodeAll f.body.length f.body = some code ∧ Relates code ops := by
  cases hd : f.decode with
  | none => simp [check, hd] at h
  | some code =>
    simp only [check, hd, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨code, decode_eq hd, code.drop 2, ?_, checkBody_sound h.2⟩
    rw [← h.1, List.take_append_drop]

/-! ## Fetch and placement

These restate private lemmas of `Silmaril.Proofs.X86.PureLeaf.Sound`, which this
topic may not import. -/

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

/-! ## The body and the epilogue -/

/-- Restoring RBP and popping past the return word make the frame's RSP write
unobservable. -/
private theorem restore (s : State) (a b c : Word) :
    ((s.write .rsp a).write .rbp b).write .rsp c = (s.write .rbp b).write .rsp c := by
  simp only [State.write, State.mk.injEq, and_true]
  funext reg
  by_cases hsp : reg = .rsp
  · subst hsp
    simp [Machine.RegisterFile.write]
  · by_cases hbp : reg = .rbp <;> simp [Machine.RegisterFile.write, hsp, hbp]

private theorem pop_length : (X86.Insn.pop .rbp).length = (Instr.pop .rbp).length := rfl

private theorem toNat_of_rip {m : MState} {base n : Nat} (rip : m.core.rip = BitVec.ofNat 64 base)
    (fits : base + n < 2 ^ 64) : m.core.rip.toNat = base := by
  rw [rip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- From the first body instruction, with RSP at the frame slot holding `saved`
and the return word above it: the body operations, `pop rbp` and `ret`. -/
private theorem simulateBody {ready : Bool} {code : List Instr} {ops : List RegisterOp}
    (r : BodyRelates ready code ops) {base : Nat} {m : MState} {exit saved : Word}
    (flags : ready = true → ∀ c : Cond, (c.eval m.core.flags).isSome = true)
    (fits : base + (encodings code).length < 2 ^ 64)
    (rip : m.core.rip = BitVec.ofNat 64 base)
    (mapped : (⟨base, encodings code⟩ : Region).LoadedIn m.memory)
    (savedSlot : m.memory.readBytes (m.core.read .rsp).toNat 8 = some (encodeWords [saved]))
    (retSlot : m.memory.readBytes (m.core.read .rsp + 8#64).toNat 8 =
      some (encodeWords [exit])) :
    AccessReturn exit (m.core.read .rsp + 8#64).toNat
      (List.replicate ops.length [] ++ [[⟨.load, (m.core.read .rsp).toNat, 8, false⟩]]) m
      ⟨{ ((evalRegisterOps ops m.core).write .rbp saved).write .rsp
          (m.core.read .rsp + 8#64 + 8#64) with rip := exit }, m.memory⟩ := by
  induction r generalizing base m with
  | done =>
    change base + (encode (.pop .rbp) ++ (encode .ret ++ [])).length < 2 ^ 64 at fits
    change (⟨base, encode (.pop .rbp) ++ (encode .ret ++ [])⟩ : Region).LoadedIn m.memory
      at mapped
    have hf : fetch m.memory m.core.rip.toNat = .decoded (.pop .rbp) (Instr.pop .rbp).length := by
      rw [toNat_of_rip rip fits]
      exact fetch_head mapped
    let popped : State := (m.core.write .rsp (m.core.read .rsp + 8#64)).write .rbp saved
    let m1 : MState :=
      ⟨{ popped with rip := m.core.rip + BitVec.ofNat 64 (Instr.pop .rbp).length }, m.memory⟩
    have he : exec (.pop .rbp) m.core m.memory = .ok m1.core m.memory := by
      rw [exec_pop]
      simp [X86.Insn.exec, popWord_of_readBytes savedSlot, m1, popped, pop_length]
    have hs : Silmaril.X86.Ext.step exit m = .retired m1 := by
      simp [Silmaril.X86.Ext.step, hf, he]
      rfl
    have rsp1 : m1.core.read .rsp = m.core.read .rsp + 8#64 := by
      simp [m1, popped, State.read, State.write]
    have rip1 : m1.core.rip = BitVec.ofNat 64 (base + (encode (.pop .rbp)).length) := by
      change m.core.rip + BitVec.ofNat 64 (Instr.pop .rbp).length = _
      rw [rip, BitVec.ofNat_add, Instr.length]
    have hf1 : fetch m1.memory m1.core.rip.toNat = .decoded .ret Instr.ret.length := by
      rw [toNat_of_rip rip1 (n := (encode .ret).length)
        (by simpa [List.length_append, Nat.add_assoc] using fits)]
      exact fetch_head (tail := []) (mapped_tail mapped)
    have pop1 : popWord m1.core m1.memory =
        some (exit, m1.core.write .rsp (m.core.read .rsp + 8#64 + 8#64)) := by
      rw [popWord_of_readBytes (by rw [rsp1]; exact retSlot), rsp1]
    have he1 : exec .ret m1.core m1.memory =
        .ok { m1.core.write .rsp (m.core.read .rsp + 8#64 + 8#64) with rip := exit } m.memory := by
      rw [exec_ret]
      simp only [X86.Insn.exec, pop1, Option.map_some]
      rfl
    have hs1 : Silmaril.X86.Ext.step exit m1 =
        .returned ⟨{ m1.core.write .rsp (m.core.read .rsp + 8#64 + 8#64) with rip := exit },
          m.memory⟩ := by
      simp [Silmaril.X86.Ext.step, hf1, he1]
    have final : ({ m1.core.write .rsp (m.core.read .rsp + 8#64 + 8#64) with rip := exit } :
        State) = { ((evalRegisterOps [] m.core).write .rbp saved).write .rsp
          (m.core.read .rsp + 8#64 + 8#64) with rip := exit } := by
      simp only [m1, popped, evalRegisterOps, List.foldl]
      rw [← restore m.core (m.core.read .rsp + 8#64)]
      rfl
    rw [final] at hs1
    refine .next hf (by simp) rfl (by simp [extAccesses, popEv]) hs (.ret hf1 ?_ hs1)
    simp [extAccesses, popEv, rsp1]
  | @next ready i op code ops head allowed tail ih =>
    change base + (encode i ++ encodings code).length < 2 ^ 64 at fits
    change (⟨base, encode i ++ encodings code⟩ : Region).LoadedIn m.memory at mapped
    have hf : fetch m.memory m.core.rip.toNat = .decoded i i.length := by
      rw [toNat_of_rip rip fits]
      exact fetch_head mapped
    obtain ⟨hn, ha, he⟩ := RegisterOp.exec_of_mem head allowed m flags
    let v := op.eval m.core
    let next : MState := ⟨{ v with rip := m.core.rip + BitVec.ofNat 64 i.length }, m.memory⟩
    have hs : Silmaril.X86.Ext.step exit m = .retired next := by
      simp [Silmaril.X86.Ext.step, hf, he, hn, next, v]
    have nextFits : base + (encode i).length + (encodings code).length < 2 ^ 64 := by
      simpa [List.length_append, Nat.add_assoc] using fits
    have nextRip : next.core.rip = BitVec.ofNat 64 (base + (encode i).length) := by
      change m.core.rip + BitVec.ofNat 64 i.length = _
      rw [rip, BitVec.ofNat_add, Instr.length]
    have nextRsp : next.core.read .rsp = m.core.read .rsp := RegisterOp.eval_read_rsp op m.core
    have run := ih (m := next) (RegisterOp.eval_cmpAfter op ready m.core flags) nextFits nextRip
      (mapped_tail mapped) (by simpa only [nextRsp] using savedSlot)
      (by simpa only [nextRsp] using retSlot)
    have finalEq : (evalRegisterOps ops next.core) = { evalRegisterOps (op :: ops) m.core with
        rip := m.core.rip + BitVec.ofNat 64 i.length } :=
      evalRegisterOps_with_rip ops v _
    rw [nextRsp, finalEq] at run
    have hl : List.replicate (op :: ops).length ([] : List Event) ++
        [[⟨.load, (m.core.read .rsp).toNat, 8, false⟩]] =
        [] :: (List.replicate ops.length [] ++ [[⟨.load, (m.core.read .rsp).toNat, 8, false⟩]]) := by
      simp [List.replicate_succ]
    rw [hl]
    exact .next hf hn rfl ha hs run

/-! ## The prologue and the whole function -/

private theorem push_length : (X86.Insn.push .rbp).length = (Instr.push .rbp).length := rfl

/-- The frame slot lies just below the return word. -/
private theorem frameSlot_add {m : MState} {exit : Word} (call : CallReady m exit) :
    frameSlot m + 8 = (m.core.read .rsp).toNat := by
  have aligned := call.aligned
  have fits := call.stackFits
  unfold frameSlot
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The prologue's two steps, then `simulateBody` from the first body instruction. -/
private theorem registers_sound {f : FunctionObject} {ops : List RegisterOp} {code : List Instr}
    (decoded : decodeAll f.body.length f.body = some code) (related : Relates code ops) :
    Correct f ops := by
  intro bias m exit mapped call frame
  obtain ⟨body, rfl, rbody⟩ := related
  have bytes : f.body = encodings (prologue ++ body) := decodeAll_eq_flatten _ decoded
  have slotAdd := frameSlot_add call
  -- The push writes only the frame slot, which is apart from the code and the return word.
  have pushed : pushWord m.core m.memory (m.core.read .rbp) =
      some (m.core.write .rsp (m.core.read .rsp - 8#64), savedMemory m) :=
    pushWord_eq_some frame.writable
  have within := (Memory.writesOnly_iff_writesWithin _ _ _ _).1 (pushWord_writesOnly pushed)
  have loadSaved : (f.atBias bias).LoadedIn (savedMemory m) := by
    intro offset n hfit
    have apart := frame.apart
    change offset + n ≤ f.body.length at hfit
    rw [within.fetchBytes (fun o ho => by
      change frameSlot m + 8 ≤ (f.atBias bias).base ∨ _ at apart
      unfold frameSlot at apart
      omega)]
    exact mapped.loaded offset n hfit
  have fits : (f.atBias bias).base + (encodings (prologue ++ body)).length < 2 ^ 64 := by
    have := mapped.fits
    rw [bytes] at this
    omega
  change (f.atBias bias).base +
    (encode (.push .rbp) ++ (encode (.mov .q (.reg .rbp) .rsp) ++ encodings body)).length <
      2 ^ 64 at fits
  have load : (⟨(f.atBias bias).base, encode (.push .rbp) ++
      (encode (.mov .q (.reg .rbp) .rsp) ++ encodings body)⟩ : Region).LoadedIn m.memory := by
    have := mapped.loaded
    rw [show (f.atBias bias) = ⟨(f.atBias bias).base, f.body⟩ from rfl, bytes] at this
    exact this
  have loadSaved' : (⟨(f.atBias bias).base, encode (.push .rbp) ++
      (encode (.mov .q (.reg .rbp) .rsp) ++ encodings body)⟩ : Region).LoadedIn
        (savedMemory m) := by
    rw [show (f.atBias bias) = ⟨(f.atBias bias).base, f.body⟩ from rfl, bytes] at loadSaved
    exact loadSaved
  -- push rbp
  have hf0 : fetch m.memory m.core.rip.toNat = .decoded (.push .rbp) (Instr.push .rbp).length := by
    rw [toNat_of_rip mapped.rip fits]
    exact fetch_head load
  let m1 : MState := ⟨{ m.core.write .rsp (m.core.read .rsp - 8#64) with
    rip := m.core.rip + BitVec.ofNat 64 (Instr.push .rbp).length }, savedMemory m⟩
  have he0 : exec (.push .rbp) m.core m.memory = .ok m1.core (savedMemory m) := by
    rw [exec_push]
    simp only [X86.Insn.exec, pushed, Option.map_some, push_length]
    rfl
  have hs0 : Silmaril.X86.Ext.step exit m = .retired m1 := by
    simp [Silmaril.X86.Ext.step, hf0, he0]
    rfl
  -- mov rbp, rsp
  have rip1 : m1.core.rip =
      BitVec.ofNat 64 ((f.atBias bias).base + (encode (.push .rbp)).length) := by
    change m.core.rip + BitVec.ofNat 64 (Instr.push .rbp).length = _
    rw [mapped.rip, BitVec.ofNat_add, Instr.length]
  have fits1 : (f.atBias bias).base + (encode (.push .rbp)).length +
      (encode (.mov .q (.reg .rbp) .rsp) ++ encodings body).length < 2 ^ 64 := by
    simpa [List.length_append, Nat.add_assoc] using fits
  have hf1 : fetch m1.memory m1.core.rip.toNat =
      .decoded (.mov .q (.reg .rbp) .rsp) (Instr.mov .q (.reg .rbp) .rsp).length := by
    rw [toNat_of_rip rip1 fits1]
    exact fetch_head (mapped_tail loadSaved')
  let m2 : MState := ⟨{ enter m.core with
    rip := m1.core.rip + BitVec.ofNat 64 (Instr.mov .q (.reg .rbp) .rsp).length }, savedMemory m⟩
  have he1 : exec (.mov .q (.reg .rbp) .rsp) m1.core m1.memory = .ok m2.core m1.memory := by
    rw [exec_mov_reg]
    simp [m1, m2, enter, Sz.write, Sz.read]
    rfl
  have hs1 : Silmaril.X86.Ext.step exit m1 = .retired m2 := by
    simp [Silmaril.X86.Ext.step, hf1, he1]
    rfl
  -- the body and the epilogue
  have rsp2 : m2.core.read .rsp = m.core.read .rsp - 8#64 := by
    simp [m2, enter]
  have rip2 : m2.core.rip = BitVec.ofNat 64 ((f.atBias bias).base +
      (encode (.push .rbp)).length + (encode (.mov .q (.reg .rbp) .rsp)).length) := by
    change m1.core.rip + BitVec.ofNat 64 (Instr.mov .q (.reg .rbp) .rsp).length = _
    rw [rip1, Instr.length]
    simp only [BitVec.ofNat_add]
  have fits2 : (f.atBias bias).base + (encode (.push .rbp)).length +
      (encode (.mov .q (.reg .rbp) .rsp)).length + (encodings body).length < 2 ^ 64 := by
    simpa [List.length_append, Nat.add_assoc] using fits
  have savedSlot : m2.memory.readBytes (m2.core.read .rsp).toNat 8 =
      some (encodeWords [m.core.read .rbp]) := by
    rw [rsp2]
    exact pushWord_readBytes pushed frame.readable
  have retSlot : m2.memory.readBytes (m2.core.read .rsp + 8#64).toNat 8 =
      some (encodeWords [exit]) := by
    rw [rsp2, BitVec.sub_add_cancel]
    change (savedMemory m).readBytes _ 8 = _
    rw [within.readBytes (fun o ho => by
      unfold frameSlot at slotAdd
      omega)]
    exact call.returnSlot
  have run := simulateBody rbody (m := m2) (fun h => nomatch h) fits2 rip2
    (mapped_tail (mapped_tail loadSaved')) savedSlot retSlot
  rw [rsp2, BitVec.sub_add_cancel] at run
  have finalEq : evalRegisterOps ops m2.core =
      { evalRegisterOps ops (enter m.core) with rip := m2.core.rip } :=
    evalRegisterOps_with_rip ops _ _
  rw [finalEq] at run
  have hacc0 : extAccesses (.push .rbp) m.core (Instr.push .rbp).length =
      [⟨.store, frameSlot m, 8, false⟩] := rfl
  have hacc1 : extAccesses (.mov .q (.reg .rbp) .rsp) m1.core
      (Instr.mov .q (.reg .rbp) .rsp).length = [] := rfl
  exact .next hf0 (by simp) rfl hacc0 hs0 (.next hf1 (by simp) rfl hacc1 hs1 run)

theorem check_sound {f : FunctionObject} {ops : List RegisterOp} (h : check f ops = true) :
    Correct f ops := by
  obtain ⟨_, decoded, related⟩ := check_relates h
  exact registers_sound decoded related

/-! ## Traces and projections -/

private theorem toRuns {exit : Word} {slot : Nat} {events : List (List Event)} {m final : MState}
    (trace : AccessReturn exit slot events m final) :
    ∃ mid, Runs exit events.length m mid ∧ Silmaril.X86.Ext.step exit mid = .returned final := by
  induction trace with
  | ret _ _ returned => exact ⟨_, Runs.nil _, returned⟩
  | next _ _ _ _ retired _ ih =>
    obtain ⟨mid, run, returned⟩ := ih
    exact ⟨mid, Runs.cons (by simp [stepOpt, retired]) run, returned⟩

theorem accessReturn_returns {exit : Word} {slot : Nat} {events : List (List Event)}
    {m final : MState} (trace : AccessReturn exit slot events m final) :
    Returns exit m final := by
  obtain ⟨_, run, done⟩ := toRuns trace
  exact Returns.intro run done

theorem accessReturn_of_firstReturn {exit : Word} {slot n : Nat} {m final : MState}
    (trace : FirstReturn exit slot n m final) :
    AccessReturn exit slot (List.replicate n []) m final := by
  induction trace with
  | ret fetched accesses returned => exact .ret fetched accesses returned
  | next fetched nonreturn fallthrough accesses retired _ ih =>
    exact .next fetched nonreturn fallthrough accesses retired ih

theorem correct_result {f : FunctionObject} {ops : List RegisterOp}
    {result : State → BitVec 32} (correct : Correct f ops)
    (value : ∀ s, ((evalRegisterOps ops (enter s)).read .rax).setWidth 32 = result s) :
    ResultCorrect f result := by
  intro bias m exit mapped call frame
  refine ⟨_, accessReturn_returns (correct mapped call frame), ?_, ?_, ?_⟩
  · exact pushWord_writesOnly (pushWord_eq_some frame.writable)
  · simp [finish]
  · simpa [finish] using value m.core

end Silmaril.Proofs.X86.FramedLeaf
