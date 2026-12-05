module

public import Silmaril.Proofs.X86.FramedLeaf.Spill.Common
import Silmaril.X86.Ext.Lemmas
import Init.Omega

public section

namespace Silmaril.Proofs.X86.FramedLeaf.Spill

open Silmaril.X86 (State MState Word Byte)
open Silmaril.X86.Ext
open Silmaril.X86.FramedLeaf.Spill
open Silmaril.X86.BufferLeaf (ReturnsWithAccesses Entry Disjoint packBE unpackBE swappedArgument)
open Silmaril.X86.MemEvent (Event extAccesses memEv rmEv popEv pushEv)
open Silmaril.Process (Memory)

/-- `sqlite3Put4byte` at `-O0`: thirteen steps from the entry to the return. -/
theorem put4_correct (entry : Word) : Correct .put4 entry := by
  intro m exit loaded h frame
  dsimp only [Effect]
  intro wbuf sepFrame sepCode
  have room : 36 ≤ (m.core.read .rsp).toNat := frame.room
  have bound := h.stackBound
  have apart := frame.apart
  simp only [Rule.frameSize, Rule.bytes, List.length_cons, List.length_nil,
    Silmaril.X86.BufferLeaf.Disjoint] at apart sepFrame sepCode
  have writable : m.memory.Permitted .write ((m.core.read .rsp).toNat - 36) 36 := frame.writable
  have readable : m.memory.Permitted .read ((m.core.read .rsp).toNat - 36) 36 := frame.readable
  have codeLen : Rule.put4.bytes.length = 31 := rfl
  let low : BitVec 32 := (m.core.read .rsi).setWidth 32
  let lowSi : Word := low.setWidth 64
  let swapped : Word := (byteSwap32 low).setWidth 64
  have addr32 : ∀ (s : State) (next : Word), s.read .rbp = m.core.read .rsp - 8#64 →
      ((Mem.ofReg .rbp none 0xffffffe8#32).addr s next).toNat = (m.core.read .rsp).toNat - 32 :=
    fun _ next rbp => rbp_slot_addr (k := 24) next rbp (by decide) (by decide) (by decide)
      (by omega)
  have addr36 : ∀ (s : State) (next : Word), s.read .rbp = m.core.read .rsp - 8#64 →
      ((Mem.ofReg .rbp none 0xffffffe4#32).addr s next).toNat = (m.core.read .rsp).toNat - 36 :=
    fun _ next rbp => rbp_slot_addr (k := 28) next rbp (by decide) (by decide) (by decide)
      (by omega)
  have addr12 : ∀ (s : State) (next : Word), s.read .rbp = m.core.read .rsp - 8#64 →
      ((Mem.ofReg .rbp none 0xfffffffc#32).addr s next).toNat = (m.core.read .rsp).toNat - 12 :=
    fun _ next rbp => rbp_slot_addr (k := 4) next rbp (by decide) (by decide) (by decide)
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
  have loaded1 : Loaded M1 entry Rule.put4.bytes :=
    loaded.of_stored stored0 (by simp only [codeLen, length_leBytes]; omega)
  -- 1: mov rbp, rsp
  have step1 := stepOpt_mov_reg_mk (exit := exit) (m := m1) (offset := 1) (len := 3)
    (sz := .q) (dst := .rbp) (src := .rsp) (result := m.core.read .rsp - 8#64)
    loaded1 rfl (by decide) (by decide +kernel) (by simp [m1, Sz.read])
  let m2 : MState := ⟨{ m1.core.write .rbp (m.core.read .rsp - 8#64) with
    rip := entry + BitVec.ofNat 64 (1 + 3) }, M1⟩
  have rbp2 : m2.core.read .rbp = m.core.read .rsp - 8#64 := by simp [m2]
  -- 2: mov [rbp-0x18], rdi
  obtain ⟨M2, step2, stored2⟩ := stepOpt_store_reg_mk (exit := exit) (m := m2) (offset := 4)
    (len := 4) (sz := .q) (mm := Mem.ofReg .rbp none 0xffffffe8#32) (r := .rdi)
    (width := 8) (value := m.core.read .rdi) loaded1 rfl (by decide) (by decide +kernel)
    (addr32 _ _ rbp2) rfl (by simp [m2, m1, Sz.read])
    (stored0.permitted (perm_sub writable (by omega) (by omega) (by omega)))
  let m3 : MState := ⟨{ m2.core with rip := entry + BitVec.ofNat 64 (4 + 4) }, M2⟩
  have loaded3 : Loaded M2 entry Rule.put4.bytes :=
    loaded1.of_stored stored2 (by simp only [codeLen, length_leBytes]; omega)
  have rbp3 : m3.core.read .rbp = m.core.read .rsp - 8#64 := by simp [m3, rbp2]
  -- 3: mov [rbp-0x1c], esi
  obtain ⟨M3, step3, stored3⟩ := stepOpt_store_reg_mk (exit := exit) (m := m3) (offset := 8)
    (len := 3) (sz := .d) (mm := Mem.ofReg .rbp none 0xffffffe4#32) (r := .rsi)
    (width := 4) (value := lowSi) loaded3 rfl (by decide) (by decide +kernel)
    (addr36 _ _ rbp3) rfl (by simp [m3, m2, m1, Sz.read, lowSi, low])
    (stored2.permitted (stored0.permitted (perm_sub writable (by omega) (by omega) (by omega))))
  let m4 : MState := ⟨{ m3.core with rip := entry + BitVec.ofNat 64 (8 + 3) }, M3⟩
  have loaded4 : Loaded M3 entry Rule.put4.bytes :=
    loaded3.of_stored stored3 (by simp only [codeLen, length_leBytes]; omega)
  have rbp4 : m4.core.read .rbp = m.core.read .rsp - 8#64 := by simp [m4, rbp3]
  -- 4: mov eax, [rbp-0x1c]
  have held4 : HoldsLE M3 ((m.core.read .rsp).toNat - 36) 4 lowSi :=
    HoldsLE.of_stored_self stored3
      (stored2.permitted (stored0.permitted (perm_sub readable (by omega) (by omega) (by omega))))
  have step4 := stepOpt_load_mk (exit := exit) (m := m4) (offset := 11) (len := 3) (sz := .d)
    (r := .rax) (mm := Mem.ofReg .rbp none 0xffffffe4#32) (width := 4) (value := lowSi)
    (result := lowSi) loaded4 rfl (by decide) (by decide +kernel) (addr36 _ _ rbp4) rfl held4
    (load32 low)
  let m5 : MState := ⟨{ m4.core.write .rax lowSi with
    rip := entry + BitVec.ofNat 64 (11 + 3) }, M3⟩
  -- 5: bswap eax
  have step5 := stepOpt_bswap_mk (exit := exit) (m := m5) (offset := 14) (len := 2) (sz := .d)
    (dst := .rax) (result := swapped) loaded4 rfl (by decide) (by decide +kernel)
    (by simp [m5, Sz.read, byteSwap, lowSi, swapped])
  let m6 : MState := ⟨{ m5.core.write .rax swapped with
    rip := entry + BitVec.ofNat 64 (14 + 2) }, M3⟩
  have rbp6 : m6.core.read .rbp = m.core.read .rsp - 8#64 := by simp [m6, m5, rbp4]
  -- 6: mov [rbp-4], eax
  obtain ⟨M6, step6, stored6⟩ := stepOpt_store_reg_mk (exit := exit) (m := m6) (offset := 16)
    (len := 3) (sz := .d) (mm := Mem.ofReg .rbp none 0xfffffffc#32) (r := .rax)
    (width := 4) (value := swapped) loaded4 rfl (by decide) (by decide +kernel)
    (addr12 _ _ rbp6) rfl (by simp [m6, Sz.read, swapped])
    (stored3.permitted (stored2.permitted
      (stored0.permitted (perm_sub writable (by omega) (by omega) (by omega)))))
  let m7 : MState := ⟨{ m6.core with rip := entry + BitVec.ofNat 64 (16 + 3) }, M6⟩
  have loaded7 : Loaded M6 entry Rule.put4.bytes :=
    loaded4.of_stored stored6 (by simp only [codeLen, length_leBytes]; omega)
  have rbp7 : m7.core.read .rbp = m.core.read .rsp - 8#64 := by simp [m7, rbp6]
  -- 7: mov edx, [rbp-4]
  have held7 : HoldsLE M6 ((m.core.read .rsp).toNat - 12) 4 swapped :=
    HoldsLE.of_stored_self stored6 (stored3.permitted (stored2.permitted
      (stored0.permitted (perm_sub readable (by omega) (by omega) (by omega)))))
  have step7 := stepOpt_load_mk (exit := exit) (m := m7) (offset := 19) (len := 3) (sz := .d)
    (r := .rdx) (mm := Mem.ofReg .rbp none 0xfffffffc#32) (width := 4) (value := swapped)
    (result := swapped) loaded7 rfl (by decide) (by decide +kernel) (addr12 _ _ rbp7) rfl held7
    (load32 (byteSwap32 low))
  let m8 : MState := ⟨{ m7.core.write .rdx swapped with
    rip := entry + BitVec.ofNat 64 (19 + 3) }, M6⟩
  have rbp8 : m8.core.read .rbp = m.core.read .rsp - 8#64 := by simp [m8, rbp7]
  -- 8: mov rax, [rbp-0x18]
  have held8 : HoldsLE M6 ((m.core.read .rsp).toNat - 32) 8 (m.core.read .rdi) := by
    have held : HoldsLE M2 ((m.core.read .rsp).toNat - 32) 8 (m.core.read .rdi) :=
      HoldsLE.of_stored_self stored2
        (stored0.permitted (perm_sub readable (by omega) (by omega) (by omega)))
    refine HoldsLE.of_stored_disjoint stored6 (HoldsLE.of_stored_disjoint stored3 held ?_) ?_
    all_goals simp only [length_leBytes]; omega
  have step8 := stepOpt_load_mk (exit := exit) (m := m8) (offset := 22) (len := 4) (sz := .q)
    (r := .rax) (mm := Mem.ofReg .rbp none 0xffffffe8#32) (width := 8)
    (value := m.core.read .rdi) (result := m.core.read .rdi) loaded7 rfl (by decide)
    (by decide +kernel) (addr32 _ _ rbp8) rfl held8
    (by simp [Nat.mod_eq_of_lt (m.core.read .rdi).isLt])
  let m9 : MState := ⟨{ m8.core.write .rax (m.core.read .rdi) with
    rip := entry + BitVec.ofNat 64 (22 + 4) }, M6⟩
  -- 9: mov [rax], edx
  obtain ⟨M9, step9, stored9⟩ := stepOpt_store_reg_mk (exit := exit) (m := m9) (offset := 26)
    (len := 2) (sz := .d) (mm := Mem.ofReg .rax none 0#32) (r := .rdx)
    (width := 4) (value := swapped) loaded7 rfl (by decide) (by decide +kernel)
    (reg_addr _ (by simp [m9])) rfl (by simp [m9, m8, Sz.read, swapped])
    (stored6.permitted (stored3.permitted (stored2.permitted (stored0.permitted wbuf))))
  let m10 : MState := ⟨{ m9.core with rip := entry + BitVec.ofNat 64 (26 + 2) }, M9⟩
  have loaded10 : Loaded M9 entry Rule.put4.bytes :=
    loaded7.of_stored stored9 (by simp only [codeLen, length_leBytes]; omega)
  -- 10: nop
  let m11 : MState := ⟨{ m10.core with
    rip := m10.core.rip + BitVec.ofNat 64 (Instr.nop 0).length }, M9⟩
  have step10 : stepOpt exit m10 = some m11 :=
    stepOpt_of_loaded (offset := 28) (len := 1) (instr := .nop 0) loaded10 rfl (by decide) (by decide +kernel)
      (by decide) (exec_nop ..)
  have rip11 : m11.core.rip = entry + BitVec.ofNat 64 29 := by
    show entry + BitVec.ofNat 64 (26 + 2) + BitVec.ofNat 64 (Instr.nop 0).length = _
    rw [show (Instr.nop 0).length = 1 from rfl, BitVec.add_assoc,
      show BitVec.ofNat 64 (26 + 2) + BitVec.ofNat 64 1 = BitVec.ofNat 64 29 from by decide]
  -- 11: pop rbp
  have rsp11 : m11.core.read .rsp = m.core.read .rsp - 8#64 := by
    simp [m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1]
  have held11 : HoldsLE M9 (m11.core.read .rsp).toNat 8 (m.core.read .rbp) := by
    rw [rsp11, sp8]
    have held : HoldsLE M1 ((m.core.read .rsp).toNat - 8) 8 (m.core.read .rbp) :=
      HoldsLE.of_stored_self stored0 (perm_sub readable (by omega) (by omega) (by omega))
    refine HoldsLE.of_stored_disjoint stored9 (HoldsLE.of_stored_disjoint stored6
      (HoldsLE.of_stored_disjoint stored3 (HoldsLE.of_stored_disjoint stored2 held ?_) ?_) ?_) ?_
    all_goals simp only [length_leBytes]; omega
  have step11 := stepOpt_pop_mk (exit := exit) (m := m11) (offset := 29) (len := 1) (r := .rbp)
    (value := m.core.read .rbp) loaded10 rip11 (by decide) (by decide +kernel) held11
  let m12 : MState := ⟨{ (m11.core.write .rsp (m11.core.read .rsp + 8#64)).write .rbp
    (m.core.read .rbp) with rip := entry + BitVec.ofNat 64 (29 + 1) }, M9⟩
  -- 12: ret
  have rsp12 : m12.core.read .rsp = m.core.read .rsp := by simp [m12, rsp11]
  have held12 : HoldsLE M9 (m12.core.read .rsp).toNat 8 exit := by
    rw [rsp12]
    refine HoldsLE.of_stored_disjoint stored9 (HoldsLE.of_stored_disjoint stored6
      (HoldsLE.of_stored_disjoint stored3 (HoldsLE.of_stored_disjoint stored2
        (HoldsLE.of_stored_disjoint stored0 h.slot ?_) ?_) ?_) ?_) ?_
    all_goals simp only [length_leBytes]; omega
  have step12 := step_returned_ret_mk (exit := exit) (m := m12) (offset := 30) (len := 1)
    loaded10 rfl (by decide) (by decide +kernel) held12
  -- The trace, its accesses and the final state.
  have f0 : fetch m.memory m.core.rip.toNat = .decoded (.push .rbp) 1 :=
    fetch_at loaded rip0 (by decide) (by decide +kernel)
  have f1 : fetch m1.memory m1.core.rip.toNat = .decoded (.mov .q (.reg .rbp) .rsp) 3 :=
    fetch_at loaded1 rfl (by decide) (by decide +kernel)
  have f2 : fetch m2.memory m2.core.rip.toNat =
      .decoded (.mov .q (.mem (Mem.ofReg .rbp none 0xffffffe8#32)) .rdi) 4 :=
    fetch_at loaded1 rfl (by decide) (by decide +kernel)
  have f3 : fetch m3.memory m3.core.rip.toNat =
      .decoded (.mov .d (.mem (Mem.ofReg .rbp none 0xffffffe4#32)) .rsi) 3 :=
    fetch_at loaded3 rfl (by decide) (by decide +kernel)
  have f4 : fetch m4.memory m4.core.rip.toNat =
      .decoded (.load .d .rax (Mem.ofReg .rbp none 0xffffffe4#32)) 3 :=
    fetch_at loaded4 rfl (by decide) (by decide +kernel)
  have f5 : fetch m5.memory m5.core.rip.toNat = .decoded (.bswap .d .rax) 2 :=
    fetch_at loaded4 rfl (by decide) (by decide +kernel)
  have f6 : fetch m6.memory m6.core.rip.toNat =
      .decoded (.mov .d (.mem (Mem.ofReg .rbp none 0xfffffffc#32)) .rax) 3 :=
    fetch_at loaded4 rfl (by decide) (by decide +kernel)
  have f7 : fetch m7.memory m7.core.rip.toNat =
      .decoded (.load .d .rdx (Mem.ofReg .rbp none 0xfffffffc#32)) 3 :=
    fetch_at loaded7 rfl (by decide) (by decide +kernel)
  have f8 : fetch m8.memory m8.core.rip.toNat =
      .decoded (.load .q .rax (Mem.ofReg .rbp none 0xffffffe8#32)) 4 :=
    fetch_at loaded7 rfl (by decide) (by decide +kernel)
  have f9 : fetch m9.memory m9.core.rip.toNat =
      .decoded (.mov .d (.mem (Mem.ofReg .rax none 0#32)) .rdx) 2 :=
    fetch_at loaded7 rfl (by decide) (by decide +kernel)
  have f10 : fetch m10.memory m10.core.rip.toNat = .decoded (.nop 0) 1 :=
    fetch_at loaded10 rfl (by decide) (by decide +kernel)
  have f11 : fetch m11.memory m11.core.rip.toNat = .decoded (.pop .rbp) 1 :=
    fetch_at loaded10 rip11 (by decide) (by decide +kernel)
  have f12 : fetch m12.memory m12.core.rip.toNat = .decoded .ret 1 :=
    fetch_at loaded10 rfl (by decide) (by decide +kernel)
  have trace := ReturnsWithAccesses.next f0 step0 (ReturnsWithAccesses.next f1 step1
    (ReturnsWithAccesses.next f2 step2 (ReturnsWithAccesses.next f3 step3
    (ReturnsWithAccesses.next f4 step4 (ReturnsWithAccesses.next f5 step5
    (ReturnsWithAccesses.next f6 step6 (ReturnsWithAccesses.next f7 step7
    (ReturnsWithAccesses.next f8 step8 (ReturnsWithAccesses.next f9 step9
    (ReturnsWithAccesses.next f10 step10 (ReturnsWithAccesses.next f11 step11
    (ReturnsWithAccesses.ret f12 step12))))))))))))
  have accesses : extAccesses (.push .rbp) m.core 1 ++
      (extAccesses (.mov .q (.reg .rbp) .rsp) m1.core 3 ++
      (extAccesses (.mov .q (.mem (Mem.ofReg .rbp none 0xffffffe8#32)) .rdi) m2.core 4 ++
      (extAccesses (.mov .d (.mem (Mem.ofReg .rbp none 0xffffffe4#32)) .rsi) m3.core 3 ++
      (extAccesses (.load .d .rax (Mem.ofReg .rbp none 0xffffffe4#32)) m4.core 3 ++
      (extAccesses (.bswap .d .rax) m5.core 2 ++
      (extAccesses (.mov .d (.mem (Mem.ofReg .rbp none 0xfffffffc#32)) .rax) m6.core 3 ++
      (extAccesses (.load .d .rdx (Mem.ofReg .rbp none 0xfffffffc#32)) m7.core 3 ++
      (extAccesses (.load .q .rax (Mem.ofReg .rbp none 0xffffffe8#32)) m8.core 4 ++
      (extAccesses (.mov .d (.mem (Mem.ofReg .rax none 0#32)) .rdx) m9.core 2 ++
      (extAccesses (.nop 0) m10.core 1 ++
      (extAccesses (.pop .rbp) m11.core 1 ++ extAccesses .ret m12.core 1))))))))))) =
      put4Accesses (m.core.read .rsp).toNat (m.core.read .rdi).toNat := by
    simp only [extAccesses, memEv, rmEv, pushEv, popEv, Sz.bytes, rsp11, rsp12, sp8,
      addr32 _ _ rbp2, addr36 _ _ rbp3, addr36 _ _ rbp4, addr12 _ _ rbp6, addr12 _ _ rbp7,
      addr32 _ _ rbp8, reg_addr (s := m9.core) (reg := .rax) (v := m.core.read .rdi) _
        (by simp [m9]), put4Accesses, List.cons_append, List.nil_append]
  have final : ({ m12.core.write .rsp (m12.core.read .rsp + 8#64) with rip := exit } : State) =
      putCore m exit := by
    rw [rsp12]
    have swap : swapped = swappedArgument m := by simp [swapped, swappedArgument, low, swap_value]
    simp only [m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, putCore, ← swap, State.write,
      State.mk.injEq, and_true]
    funext reg
    simp only [Silmaril.Machine.RegisterFile.write]
    by_cases hsp : reg = .rsp
    · simp [hsp]
    · by_cases hbp : reg = .rbp
      · simp [hbp, State.read]
      · by_cases hdx : reg = .rdx
        · simp [hdx]
        · by_cases hax : reg = .rax <;> simp [hsp, hbp, hdx, hax]
  rw [accesses, final] at trace
  refine ⟨M9, trace, ?_, ?_⟩
  · have frameW (address : Nat) (bytes : List Byte) (before after : Memory)
        (stored : Stored before after address bytes)
        (inside : ∀ o < bytes.length, InFrame .put4 m (address + o)) :
        Memory.WritesWithin before after (fun a => InFrame .put4 m a ∨
          ((m.core.read .rdi).toNat ≤ a ∧ a < (m.core.read .rdi).toNat + 4)) :=
      stored.writesWithin fun o ho => .inl (inside o ho)
    have w0 := frameW _ _ _ _ stored0 (fun o ho => by
      simp only [length_leBytes] at ho; simp only [InFrame, Rule.frameSize]; omega)
    have w2 := frameW _ _ _ _ stored2 (fun o ho => by
      simp only [length_leBytes] at ho; simp only [InFrame, Rule.frameSize]; omega)
    have w3 := frameW _ _ _ _ stored3 (fun o ho => by
      simp only [length_leBytes] at ho; simp only [InFrame, Rule.frameSize]; omega)
    have w6 := frameW _ _ _ _ stored6 (fun o ho => by
      simp only [length_leBytes] at ho; simp only [InFrame, Rule.frameSize]; omega)
    have w9 := stored9.writesWithin (inside := fun a => InFrame .put4 m a ∨
        ((m.core.read .rdi).toNat ≤ a ∧ a < (m.core.read .rdi).toNat + 4))
      (fun o ho => by simp only [length_leBytes] at ho; exact .inr (by omega))
    exact (((w0.trans w2).trans w3).trans w6).trans w9
  · intro index hindex
    have installed := stored9.installed index (by simpa [length_leBytes] using hindex)
    rw [installed, ← List.getElem?_eq_getElem, show leBytes swapped 4 = unpackBE low from
      store_bytes low]

end Silmaril.Proofs.X86.FramedLeaf.Spill
