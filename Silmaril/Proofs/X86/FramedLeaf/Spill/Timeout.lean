module

public import Silmaril.Proofs.X86.FramedLeaf.Spill.Common
import Silmaril.X86.Ext.Lemmas
import Silmaril.X86.Ext.Flags
import Init.Omega

public section

namespace Silmaril.Proofs.X86.FramedLeaf.Spill

open Silmaril.X86 (State MState Word Byte)
open Silmaril.X86.Ext
open Silmaril.X86.FramedLeaf.Spill
open Silmaril.X86.BufferLeaf (ReturnsWithAccesses Entry Disjoint)
open Silmaril.X86.MemEvent (Event extAccesses memEv rmEv popEv pushEv aluKind)
open Silmaril.Process (Memory)

set_option maxHeartbeats 1000000 in
/-- `sqlite3_setlk_timeout` at `-O0`: the spills and the compare, either branch,
and the shared epilogue. -/
theorem timeout_correct (entry : Word) : Correct .setlkTimeout entry := by
  intro m exit loaded h frame
  dsimp only [Effect]
  have room : 24 ≤ (m.core.read .rsp).toNat := frame.room
  have bound := h.stackBound
  have apart := frame.apart
  simp only [Rule.frameSize, Rule.bytes, List.length_cons, List.length_nil,
    Silmaril.X86.BufferLeaf.Disjoint] at apart
  have writable : m.memory.Permitted .write ((m.core.read .rsp).toNat - 24) 24 := frame.writable
  have readable : m.memory.Permitted .read ((m.core.read .rsp).toNat - 24) 24 := frame.readable
  have codeLen : Rule.setlkTimeout.bytes.length = 34 := rfl
  let low : BitVec 32 := (m.core.read .rsi).setWidth 32
  let lowSi : Word := low.setWidth 64
  let lowDx : Word := ((m.core.read .rdx).setWidth 32).setWidth 64
  have addr16 : ∀ (s : State) (next : Word), s.read .rbp = m.core.read .rsp - 8#64 →
      ((Mem.ofReg .rbp none 0xfffffff8#32).addr s next).toNat = (m.core.read .rsp).toNat - 16 :=
    fun _ next rbp => rbp_slot_addr (k := 8) next rbp (by decide) (by decide) (by decide)
      (by omega)
  have addr20 : ∀ (s : State) (next : Word), s.read .rbp = m.core.read .rsp - 8#64 →
      ((Mem.ofReg .rbp none 0xfffffff4#32).addr s next).toNat = (m.core.read .rsp).toNat - 20 :=
    fun _ next rbp => rbp_slot_addr (k := 12) next rbp (by decide) (by decide) (by decide)
      (by omega)
  have addr24 : ∀ (s : State) (next : Word), s.read .rbp = m.core.read .rsp - 8#64 →
      ((Mem.ofReg .rbp none 0xfffffff0#32).addr s next).toNat = (m.core.read .rsp).toNat - 24 :=
    fun _ next rbp => rbp_slot_addr (k := 16) next rbp (by decide) (by decide) (by decide)
      (by omega)
  -- 0: push rbp
  have rip0 : m.core.rip = entry + BitVec.ofNat 64 0 := by simpa using h.rip
  have sp8 : (m.core.read .rsp - 8#64).toNat = (m.core.read .rsp).toNat - 8 :=
    toNat_sub_ofNat (k := 8) (by omega)
  obtain ⟨M1, step0, stored0⟩ := stepOpt_push_mk (exit := exit) (r := .rbp) loaded rip0
    (len := 1) (by decide) (by decide +kernel)
    (by rw [sp8]; exact perm_sub writable (by omega) (by omega) (by omega))
  rw [sp8, encodeWords_eq_leBytes] at stored0
  let m1 : MState := ⟨{ m.core.write .rsp (m.core.read .rsp - 8#64) with
    rip := entry + BitVec.ofNat 64 (0 + 1) }, M1⟩
  have loaded1 : Loaded M1 entry Rule.setlkTimeout.bytes :=
    loaded.of_stored stored0 (by simp only [codeLen, length_leBytes]; omega)
  -- 1: mov rbp, rsp
  have step1 := stepOpt_mov_reg_mk (exit := exit) (m := m1) (offset := 1) (len := 3)
    (sz := .q) (dst := .rbp) (src := .rsp) (result := m.core.read .rsp - 8#64)
    loaded1 rfl (by decide) (by decide +kernel) (by simp [m1, Sz.read])
  let m2 : MState := ⟨{ m1.core.write .rbp (m.core.read .rsp - 8#64) with
    rip := entry + BitVec.ofNat 64 (1 + 3) }, M1⟩
  have rbp2 : m2.core.read .rbp = m.core.read .rsp - 8#64 := by simp [m2]
  -- 2: mov [rbp-8], rdi
  obtain ⟨M2, step2, stored2⟩ := stepOpt_store_reg_mk (exit := exit) (m := m2) (offset := 4)
    (len := 4) (sz := .q) (mm := Mem.ofReg .rbp none 0xfffffff8#32) (r := .rdi)
    (width := 8) (value := m.core.read .rdi) loaded1 rfl (by decide) (by decide +kernel)
    (addr16 _ _ rbp2) rfl (by simp [m2, m1, Sz.read])
    (stored0.permitted (perm_sub writable (by omega) (by omega) (by omega)))
  let m3 : MState := ⟨{ m2.core with rip := entry + BitVec.ofNat 64 (4 + 4) }, M2⟩
  have loaded3 : Loaded M2 entry Rule.setlkTimeout.bytes :=
    loaded1.of_stored stored2 (by simp only [codeLen, length_leBytes]; omega)
  have rbp3 : m3.core.read .rbp = m.core.read .rsp - 8#64 := by simp [m3, rbp2]
  -- 3: mov [rbp-0xc], esi
  obtain ⟨M3, step3, stored3⟩ := stepOpt_store_reg_mk (exit := exit) (m := m3) (offset := 8)
    (len := 3) (sz := .d) (mm := Mem.ofReg .rbp none 0xfffffff4#32) (r := .rsi)
    (width := 4) (value := lowSi) loaded3 rfl (by decide) (by decide +kernel)
    (addr20 _ _ rbp3) rfl (by simp [m3, m2, m1, Sz.read, lowSi, low])
    (stored2.permitted (stored0.permitted (perm_sub writable (by omega) (by omega) (by omega))))
  let m4 : MState := ⟨{ m3.core with rip := entry + BitVec.ofNat 64 (8 + 3) }, M3⟩
  have loaded4 : Loaded M3 entry Rule.setlkTimeout.bytes :=
    loaded3.of_stored stored3 (by simp only [codeLen, length_leBytes]; omega)
  have rbp4 : m4.core.read .rbp = m.core.read .rsp - 8#64 := by simp [m4, rbp3]
  -- 4: mov [rbp-0x10], edx
  obtain ⟨M4, step4, stored4⟩ := stepOpt_store_reg_mk (exit := exit) (m := m4) (offset := 11)
    (len := 3) (sz := .d) (mm := Mem.ofReg .rbp none 0xfffffff0#32) (r := .rdx)
    (width := 4) (value := lowDx) loaded4 rfl (by decide) (by decide +kernel)
    (addr24 _ _ rbp4) rfl (by simp [m4, m3, m2, m1, Sz.read, lowDx])
    (stored3.permitted (stored2.permitted
      (stored0.permitted (perm_sub writable (by omega) (by omega) (by omega)))))
  let m5 : MState := ⟨{ m4.core with rip := entry + BitVec.ofNat 64 (11 + 3) }, M4⟩
  have loaded5 : Loaded M4 entry Rule.setlkTimeout.bytes :=
    loaded4.of_stored stored4 (by simp only [codeLen, length_leBytes]; omega)
  have rbp5 : m5.core.read .rbp = m.core.read .rsp - 8#64 := by simp [m5, rbp4]
  -- 5: cmp dword [rbp-0xc], -1
  have held5 : HoldsLE M4 ((m.core.read .rsp).toNat - 20) 4 lowSi := by
    have held : HoldsLE M3 ((m.core.read .rsp).toNat - 20) 4 lowSi :=
      HoldsLE.of_stored_self stored3
        (stored2.permitted (stored0.permitted (perm_sub readable (by omega) (by omega) (by omega))))
    refine HoldsLE.of_stored_disjoint stored4 held ?_
    simp only [length_leBytes]; omega
  have step5 := stepOpt_cmpI8_mem_mk (exit := exit) (m := m5) (offset := 14) (len := 4)
    (sz := .d) (mm := Mem.ofReg .rbp none 0xfffffff4#32) (imm := 0xff#8) (width := 4)
    (value := lowSi) loaded5 rfl (by decide) (by decide +kernel) (addr20 _ _ rbp5) rfl held5
  let flagsCmp := AluOp.flagsN .cmp low 0xffffffff#32
  have cmpArgs : AluOp.flagsN .cmp
      ((BitVec.ofNat 64 (lowSi.toNat % 2 ^ (8 * 4))).setWidth Sz.d.bits)
      ((0xff#8).signExtend Sz.d.bits) = flagsCmp := by
    have arg : (BitVec.ofNat 64 (lowSi.toNat % 2 ^ (8 * 4))).setWidth Sz.d.bits = low := by
      have b := low.isLt
      simp [lowSi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt b]
    rw [arg]
    have sext : (0xff#8).signExtend 32 = 0xffffffff#32 := by decide
    show AluOp.flagsN .cmp low ((0xff#8).signExtend 32) = flagsCmp
    rw [sext]
  let m6 : MState := ⟨{ m5.core with
    flags := flagsCmp,
    rip := entry + BitVec.ofNat 64 (14 + 4) }, M4⟩
  have step5' : stepOpt exit m5 = some m6 := by rw [step5, cmpArgs]
  have cond : Cond.ge.eval m6.core.flags = some (!low.slt 0xffffffff#32) := by
    show Cond.ge.eval (subFlagsN low 0xffffffff#32) = _
    rw [eval_subFlagsN]
    rfl
  have rbp6 : m6.core.read .rbp = m.core.read .rsp - 8#64 := by simp [m6, rbp5]
  have rsp6 : m6.core.read .rsp = m.core.read .rsp - 8#64 := by
    simp [m6, m5, m4, m3, m2, m1]
  -- The shared epilogue from offset 32.
  have heldSaved : HoldsLE M4 ((m.core.read .rsp).toNat - 8) 8 (m.core.read .rbp) := by
    have held : HoldsLE M1 ((m.core.read .rsp).toNat - 8) 8 (m.core.read .rbp) :=
      HoldsLE.of_stored_self stored0 (perm_sub readable (by omega) (by omega) (by omega))
    refine HoldsLE.of_stored_disjoint stored4 (HoldsLE.of_stored_disjoint stored3
      (HoldsLE.of_stored_disjoint stored2 held ?_) ?_) ?_
    all_goals simp only [length_leBytes]; omega
  have heldExit : HoldsLE M4 (m.core.read .rsp).toNat 8 exit := by
    refine HoldsLE.of_stored_disjoint stored4 (HoldsLE.of_stored_disjoint stored3
      (HoldsLE.of_stored_disjoint stored2 (HoldsLE.of_stored_disjoint stored0 h.slot ?_) ?_) ?_) ?_
    all_goals simp only [length_leBytes]; omega
  have tail : ∀ core : State, core.rip = entry + BitVec.ofNat 64 32 →
      core.read .rsp = m.core.read .rsp - 8#64 →
      ReturnsWithAccesses exit ⟨core, M4⟩
        ⟨{ ((core.write .rsp (core.read .rsp + 8#64)).write .rbp (m.core.read .rbp)).write .rsp
            (m.core.read .rsp + 8#64) with rip := exit }, M4⟩
        [⟨.load, (m.core.read .rsp).toNat - 8, 8, false⟩,
          ⟨.load, (m.core.read .rsp).toNat, 8, false⟩] := by
    intro core hrip hrsp
    have heldP : HoldsLE M4 (core.read .rsp).toNat 8 (m.core.read .rbp) := by
      rw [hrsp, sp8]; exact heldSaved
    have stepP := stepOpt_pop_mk (exit := exit) (m := ⟨core, M4⟩) (offset := 32) (len := 1)
      (r := .rbp) (value := m.core.read .rbp) loaded5 hrip (by decide) (by decide +kernel) heldP
    let sP : MState := ⟨{ (core.write .rsp (core.read .rsp + 8#64)).write .rbp (m.core.read .rbp)
      with rip := entry + BitVec.ofNat 64 (32 + 1) }, M4⟩
    have rspP : sP.core.read .rsp = m.core.read .rsp := by simp [sP, hrsp]
    have stepR := step_returned_ret_mk (exit := exit) (m := sP) (offset := 33) (len := 1)
      loaded5 rfl (by decide) (by decide +kernel) (by rw [rspP]; exact heldExit)
    have fP : fetch M4 core.rip.toNat = .decoded (.pop .rbp) 1 :=
      fetch_at (m := ⟨core, M4⟩) loaded5 hrip (by decide) (by decide +kernel)
    have fR : fetch sP.memory sP.core.rip.toNat = .decoded .ret 1 :=
      fetch_at loaded5 rfl (by decide) (by decide +kernel)
    have t := ReturnsWithAccesses.next fP stepP (ReturnsWithAccesses.ret fR stepR)
    rw [rspP] at t
    have acc : extAccesses (.pop .rbp) core 1 ++ extAccesses .ret sP.core 1 =
        [⟨.load, (m.core.read .rsp).toNat - 8, 8, false⟩,
          ⟨.load, (m.core.read .rsp).toNat, 8, false⟩] := by
      simp only [extAccesses, popEv, hrsp, rspP, sp8, List.cons_append, List.nil_append]
    rw [acc] at t
    exact t
  -- The prefix accesses, shared by both branches.
  have f0 : fetch m.memory m.core.rip.toNat = .decoded (.push .rbp) 1 :=
    fetch_at (m := m) loaded rip0 (by decide) (by decide +kernel)
  have f1 : fetch m1.memory m1.core.rip.toNat = .decoded (.mov .q (.reg .rbp) .rsp) 3 :=
    fetch_at (m := m1) loaded1 rfl (by decide) (by decide +kernel)
  have f2 : fetch m2.memory m2.core.rip.toNat =
      .decoded (.mov .q (.mem (Mem.ofReg .rbp none 0xfffffff8#32)) .rdi) 4 :=
    fetch_at (m := m2) loaded1 rfl (by decide) (by decide +kernel)
  have f3 : fetch m3.memory m3.core.rip.toNat =
      .decoded (.mov .d (.mem (Mem.ofReg .rbp none 0xfffffff4#32)) .rsi) 3 :=
    fetch_at (m := m3) loaded3 rfl (by decide) (by decide +kernel)
  have f4 : fetch m4.memory m4.core.rip.toNat =
      .decoded (.mov .d (.mem (Mem.ofReg .rbp none 0xfffffff0#32)) .rdx) 3 :=
    fetch_at (m := m4) loaded4 rfl (by decide) (by decide +kernel)
  have f5 : fetch m5.memory m5.core.rip.toNat =
      .decoded (.aluI8 .d .cmp (.mem (Mem.ofReg .rbp none 0xfffffff4#32)) 0xff#8) 4 :=
    fetch_at (m := m5) loaded5 rfl (by decide) (by decide +kernel)
  have f6 : fetch m6.memory m6.core.rip.toNat = .decoded (.jcc8 .ge 0x07#8) 2 :=
    fetch_at (m := m6) loaded5 rfl (by decide) (by decide +kernel)
  have prefixAcc : ∀ later : List Event,
      extAccesses (.push .rbp) m.core 1 ++
      (extAccesses (.mov .q (.reg .rbp) .rsp) m1.core 3 ++
      (extAccesses (.mov .q (.mem (Mem.ofReg .rbp none 0xfffffff8#32)) .rdi) m2.core 4 ++
      (extAccesses (.mov .d (.mem (Mem.ofReg .rbp none 0xfffffff4#32)) .rsi) m3.core 3 ++
      (extAccesses (.mov .d (.mem (Mem.ofReg .rbp none 0xfffffff0#32)) .rdx) m4.core 3 ++
      (extAccesses (.aluI8 .d .cmp (.mem (Mem.ofReg .rbp none 0xfffffff4#32)) 0xff#8) m5.core 4 ++
      (extAccesses (.jcc8 .ge 0x07#8) m6.core 2 ++ later)))))) =
      [⟨.store, (m.core.read .rsp).toNat - 8, 8, false⟩,
        ⟨.store, (m.core.read .rsp).toNat - 16, 8, false⟩,
        ⟨.store, (m.core.read .rsp).toNat - 20, 4, false⟩,
        ⟨.store, (m.core.read .rsp).toNat - 24, 4, false⟩,
        ⟨.load, (m.core.read .rsp).toNat - 20, 4, false⟩] ++ later := by
    intro later
    simp only [extAccesses, memEv, rmEv, pushEv, aluKind, ↓reduceIte, Sz.bytes, sp8,
      addr16 _ _ rbp2, addr20 _ _ rbp3, addr24 _ _ rbp4, addr20 _ _ rbp5, List.cons_append,
      List.nil_append]
  have writes : Memory.WritesWithin m.memory M4 (InFrame .setlkTimeout m) :=
    (((writesWithin_frame (rule := .setlkTimeout) stored0 (by simp only [Rule.frameSize]; omega)
        (by rw [length_leBytes]; omega)).trans
      (writesWithin_frame (rule := .setlkTimeout) stored2 (by simp only [Rule.frameSize]; omega)
        (by rw [length_leBytes]; omega))).trans
      (writesWithin_frame (rule := .setlkTimeout) stored3 (by simp only [Rule.frameSize]; omega)
        (by rw [length_leBytes]; omega))).trans
      (writesWithin_frame (rule := .setlkTimeout) stored4 (by simp only [Rule.frameSize]; omega)
        (by rw [length_leBytes]; omega))
  have finalCore : ∀ (core : State) (v : Word), core.read .rsp = m.core.read .rsp - 8#64 →
      core.flags = flagsCmp → core.fsBase = m.core.fsBase →
      (∀ r, r ≠ .rax → r ≠ .rsp → r ≠ .rbp → core.read r = m.core.read r) →
      core.read .rax = v → v = timeoutResult m →
      ({ ((core.write .rsp (core.read .rsp + 8#64)).write .rbp (m.core.read .rbp)).write .rsp
          (m.core.read .rsp + 8#64) with rip := exit } : State) = timeoutCore m exit := by
    intro core v hrsp hflags hfs hregs hrax hv
    obtain ⟨regs, rip, flags, fs⟩ := core
    simp only [State.read] at hrsp hregs hrax
    simp only at hflags hfs
    subst hflags hfs
    simp only [timeoutCore, State.write]
    congr 1
    funext reg
    simp only [Silmaril.Machine.RegisterFile.write]
    by_cases hsp : reg = .rsp
    · simp [hsp]
    · by_cases hbp : reg = .rbp
      · simp [hbp, State.read]
      · by_cases hax : reg = .rax
        · simp [hax, hrax, hv]
        · simp only [hsp, hbp, hax, ↓reduceIte]
          exact hregs reg hax hsp hbp
  refine ⟨M4, ?_, writes⟩
  have regs6 : ∀ r, r ≠ .rax → r ≠ .rsp → r ≠ .rbp → m6.core.read r = m.core.read r := by
    intro r hax hsp hbp
    simp [m6, m5, m4, m3, m2, m1, State.read, State.write, Silmaril.Machine.RegisterFile.write,
      hsp, hbp]
  by_cases lt : low.slt 0xffffffff#32
  · -- Not taken: mov eax, 25; jmp to the epilogue.
    have step6 := stepOpt_jcc8_mk (exit := exit) (m := m6) (offset := 18) (len := 2) (c := .ge)
      (rel := 0x07#8) (taken := false) (target := entry + BitVec.ofNat 64 (18 + 2)) loaded5 rfl
      (by decide) (by decide +kernel) (by rw [cond, lt]; rfl) (by simp)
    let m7 : MState := ⟨{ m6.core with rip := entry + BitVec.ofNat 64 (18 + 2) }, M4⟩
    let m8 : MState := ⟨{ m7.core.write .rax ((0x19#32).setWidth 64) with
      rip := m7.core.rip + BitVec.ofNat 64 (Instr.movI32 .rax 0x19#32).length }, M4⟩
    have step7 : stepOpt exit m7 = some m8 :=
      stepOpt_of_loaded (offset := 20) (len := 5) (instr := .movI32 .rax 0x19#32) loaded5 rfl
        (by decide) (by decide +kernel) (by decide) (exec_movI32 ..)
    have rip8 : m8.core.rip = entry + BitVec.ofNat 64 25 := by
      show entry + BitVec.ofNat 64 (18 + 2) + BitVec.ofNat 64 (Instr.movI32 .rax 0x19#32).length = _
      rw [show (Instr.movI32 .rax 0x19#32).length = 5 from rfl, BitVec.add_assoc,
        show BitVec.ofNat 64 (18 + 2) + BitVec.ofNat 64 5 = BitVec.ofNat 64 25 from by decide]
    have step8 := stepOpt_jmp8_mk (exit := exit) (m := m8) (offset := 25) (len := 2)
      (rel := 0x05#8) (target := entry + BitVec.ofNat 64 32) loaded5 rip8 (by decide)
      (by decide +kernel)
      (by rw [BitVec.add_assoc]; exact congrArg (entry + ·) (by decide))
    let m9 : MState := ⟨{ m8.core with rip := entry + BitVec.ofNat 64 32 }, M4⟩
    have f7 : fetch m7.memory m7.core.rip.toNat = .decoded (.movI32 .rax 0x19#32) 5 :=
      fetch_at (m := m7) loaded5 rfl (by decide) (by decide +kernel)
    have f8 : fetch m8.memory m8.core.rip.toNat = .decoded (.jmp8 0x05#8) 2 :=
      fetch_at (m := m8) loaded5 rip8 (by decide) (by decide +kernel)
    have rsp9 : m9.core.read .rsp = m.core.read .rsp - 8#64 := by simp [m9, m8, m7, rsp6]
    have trace := ReturnsWithAccesses.next f0 step0 (ReturnsWithAccesses.next f1 step1
      (ReturnsWithAccesses.next f2 step2 (ReturnsWithAccesses.next f3 step3
      (ReturnsWithAccesses.next f4 step4 (ReturnsWithAccesses.next f5 step5'
      (ReturnsWithAccesses.next f6 step6 (ReturnsWithAccesses.next f7 step7
      (ReturnsWithAccesses.next f8 step8 (tail m9.core rfl rsp9)))))))))
    have acc : extAccesses (.movI32 .rax 0x19#32) m7.core 5 ++
        (extAccesses (.jmp8 0x05#8) m8.core 2 ++
          [⟨.load, (m.core.read .rsp).toNat - 8, 8, false⟩,
            ⟨.load, (m.core.read .rsp).toNat, 8, false⟩]) =
        [⟨.load, (m.core.read .rsp).toNat - 8, 8, false⟩,
          ⟨.load, (m.core.read .rsp).toNat, 8, false⟩] := rfl
    rw [acc, prefixAcc, finalCore m9.core (25#64) rsp9 rfl rfl
      (fun r hax hsp hbp => by simp [m9, m8, m7, hax, regs6 r hax hsp hbp])
      (by simp [m9, m8]) (by simp [timeoutResult, low, lt])] at trace
    exact trace
  · -- Taken: jump to mov eax, 0.
    have target27 : (if true then entry + BitVec.ofNat 64 (18 + 2) + (0x07#8).signExtend 64
        else entry + BitVec.ofNat 64 (18 + 2)) = entry + BitVec.ofNat 64 27 := by
      simp only [↓reduceIte]
      rw [BitVec.add_assoc]
      exact congrArg (entry + ·) (by decide)
    have step6 := stepOpt_jcc8_mk (exit := exit) (m := m6) (offset := 18) (len := 2) (c := .ge)
      (rel := 0x07#8) (taken := true) (target := entry + BitVec.ofNat 64 27) loaded5 rfl
      (by decide) (by decide +kernel) (by rw [cond]; simp [lt]) target27
    let m7 : MState := ⟨{ m6.core with rip := entry + BitVec.ofNat 64 27 }, M4⟩
    let m8 : MState := ⟨{ m7.core.write .rax ((0#32).setWidth 64) with
      rip := m7.core.rip + BitVec.ofNat 64 (Instr.movI32 .rax 0#32).length }, M4⟩
    have rip7 : m7.core.rip = entry + BitVec.ofNat 64 27 := rfl
    have step7 : stepOpt exit m7 = some m8 :=
      stepOpt_of_loaded (offset := 27) (len := 5) (instr := .movI32 .rax 0#32) loaded5 rip7
        (by decide) (by decide +kernel) (by decide) (exec_movI32 ..)
    have rip8 : m8.core.rip = entry + BitVec.ofNat 64 32 := by
      show entry + BitVec.ofNat 64 27 + BitVec.ofNat 64 (Instr.movI32 .rax 0#32).length = _
      rw [show (Instr.movI32 .rax 0#32).length = 5 from rfl, BitVec.add_assoc,
        show BitVec.ofNat 64 27 + BitVec.ofNat 64 5 = BitVec.ofNat 64 32 from by decide]
    have f7 : fetch m7.memory m7.core.rip.toNat = .decoded (.movI32 .rax 0#32) 5 :=
      fetch_at (m := m7) loaded5 rip7 (by decide) (by decide +kernel)
    have rsp8 : m8.core.read .rsp = m.core.read .rsp - 8#64 := by simp [m8, m7, rsp6]
    have trace := ReturnsWithAccesses.next f0 step0 (ReturnsWithAccesses.next f1 step1
      (ReturnsWithAccesses.next f2 step2 (ReturnsWithAccesses.next f3 step3
      (ReturnsWithAccesses.next f4 step4 (ReturnsWithAccesses.next f5 step5'
      (ReturnsWithAccesses.next f6 step6 (ReturnsWithAccesses.next f7 step7
      (tail m8.core rip8 rsp8))))))))
    have acc : extAccesses (.movI32 .rax 0#32) m7.core 5 ++
          [⟨.load, (m.core.read .rsp).toNat - 8, 8, false⟩,
            ⟨.load, (m.core.read .rsp).toNat, 8, false⟩] =
        [⟨.load, (m.core.read .rsp).toNat - 8, 8, false⟩,
          ⟨.load, (m.core.read .rsp).toNat, 8, false⟩] := rfl
    rw [acc, prefixAcc, finalCore m8.core (0#64) rsp8 rfl rfl
      (fun r hax hsp hbp => by simp [m8, m7, hax, regs6 r hax hsp hbp])
      (by simp [m8]) (by simp [timeoutResult, low, lt])] at trace
    exact trace

end Silmaril.Proofs.X86.FramedLeaf.Spill
