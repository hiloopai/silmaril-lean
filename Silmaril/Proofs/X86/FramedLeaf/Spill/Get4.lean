module

public import Silmaril.Proofs.X86.FramedLeaf.Spill.Common
import Init.Omega

public section

namespace Silmaril.Proofs.X86.FramedLeaf.Spill

open Silmaril.X86 (State MState Word Byte)
open Silmaril.X86.Ext
open Silmaril.X86.FramedLeaf.Spill
open Silmaril.X86.BufferLeaf (ReturnsWithAccesses Entry Disjoint packBE returnCore)
open Silmaril.X86.MemEvent (Event extAccesses memEv rmEv popEv pushEv)
open Silmaril.Process (Memory)

/-- `sqlite3Get4byte` at `-O0`: ten steps from the entry to the return. -/
theorem get4_correct (entry : Word) : Correct .get4 entry := by
  intro m exit loaded h frame
  dsimp only [Effect]
  intro a b c d read sep
  have room : 32 ≤ (m.core.read .rsp).toNat := frame.room
  have bound := h.stackBound
  have apart := frame.apart
  simp only [Rule.frameSize, Rule.bytes, List.length_cons, List.length_nil,
    Silmaril.X86.BufferLeaf.Disjoint] at apart sep
  have writable : m.memory.Permitted .write ((m.core.read .rsp).toNat - 32) 32 := frame.writable
  have readable : m.memory.Permitted .read ((m.core.read .rsp).toNat - 32) 32 := frame.readable
  have codeLen : Rule.get4.bytes.length = 24 := rfl
  let little : Word := (packBE d c b a).setWidth 64
  let big : Word := (packBE a b c d).setWidth 64
  have little_load : ((BitVec.ofNat 64 (little.toNat % 2 ^ (8 * 4))).setWidth Sz.d.bits).setWidth 64
      = little := by
    have bound := (packBE d c b a).isLt
    simp [little, BitVec.toNat_setWidth, Nat.mod_eq_of_lt bound]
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
  have loaded1 : Loaded M1 entry Rule.get4.bytes :=
    loaded.of_stored stored0 (by simp only [codeLen, length_leBytes]; omega)
  -- 1: mov rbp, rsp
  have step1 := stepOpt_mov_reg_mk (exit := exit) (m := m1) (offset := 1) (len := 3)
    (sz := .q) (dst := .rbp) (src := .rsp) (result := m.core.read .rsp - 8#64)
    loaded1 rfl (by decide) (by decide +kernel) (by simp [m1, Sz.read])
  let m2 : MState := ⟨{ m1.core.write .rbp (m.core.read .rsp - 8#64) with
    rip := entry + BitVec.ofNat 64 (1 + 3) }, M1⟩
  -- 2: mov [rbp-0x18], rdi
  have addr32 : ∀ (s : State) (next : Word), s.read .rbp = m.core.read .rsp - 8#64 →
      ((Mem.ofReg .rbp none 0xffffffe8#32).addr s next).toNat = (m.core.read .rsp).toNat - 32 :=
    fun _ next rbp => rbp_slot_addr (k := 24) next rbp (by decide) (by decide) (by decide)
      (by omega)
  have addr12 : ∀ (s : State) (next : Word), s.read .rbp = m.core.read .rsp - 8#64 →
      ((Mem.ofReg .rbp none 0xfffffffc#32).addr s next).toNat = (m.core.read .rsp).toNat - 12 :=
    fun _ next rbp => rbp_slot_addr (k := 4) next rbp (by decide) (by decide) (by decide)
      (by omega)
  have rbp2 : m2.core.read .rbp = m.core.read .rsp - 8#64 := by simp [m2]
  obtain ⟨M3, step2, stored2⟩ := stepOpt_store_reg_mk (exit := exit) (m := m2) (offset := 4)
    (len := 4) (sz := .q) (mm := Mem.ofReg .rbp none 0xffffffe8#32) (r := .rdi)
    (width := 8) (value := m.core.read .rdi) loaded1 rfl (by decide) (by decide +kernel)
    (addr32 _ _ rbp2) rfl (by simp [m2, m1, Sz.read])
    (stored0.permitted (perm_sub writable (by omega) (by omega) (by omega)))
  let m3 : MState := ⟨{ m2.core with rip := entry + BitVec.ofNat 64 (4 + 4) }, M3⟩
  have loaded3 : Loaded M3 entry Rule.get4.bytes :=
    loaded1.of_stored stored2 (by simp only [codeLen, length_leBytes]; omega)
  -- 3: mov rax, [rbp-0x18]
  have held3 : HoldsLE M3 ((m.core.read .rsp).toNat - 32) 8 (m.core.read .rdi) :=
    HoldsLE.of_stored_self stored2
      (stored0.permitted (perm_sub readable (by omega) (by omega) (by omega)))
  have step3 := stepOpt_load_mk (exit := exit) (m := m3) (offset := 8) (len := 4) (sz := .q)
    (r := .rax) (mm := Mem.ofReg .rbp none 0xffffffe8#32) (width := 8)
    (value := m.core.read .rdi) (result := m.core.read .rdi) loaded3 rfl (by decide)
    (by decide +kernel) (addr32 _ _ (by simp [m3, rbp2])) rfl held3
    (by simp [Nat.mod_eq_of_lt (m.core.read .rdi).isLt])
  let m4 : MState := ⟨{ m3.core.write .rax (m.core.read .rdi) with
    rip := entry + BitVec.ofNat 64 (8 + 4) }, M3⟩
  -- 4: mov eax, [rax]
  have heldBuf : HoldsLE M3 (m.core.read .rdi).toNat 4 little := by
    have held : HoldsLE m.memory (m.core.read .rdi).toNat 4 little := by
      simpa [HoldsLE, little, leBytes_pack] using read
    refine HoldsLE.of_stored_disjoint stored2 (HoldsLE.of_stored_disjoint stored0 held ?_) ?_
    · simp only [length_leBytes]; omega
    · simp only [length_leBytes]; omega
  have step4 := stepOpt_load_mk (exit := exit) (m := m4) (offset := 12) (len := 2) (sz := .d)
    (r := .rax) (mm := Mem.ofReg .rax none 0#32) (width := 4) (value := little)
    (result := little) loaded3 rfl (by decide) (by decide +kernel)
    (reg_addr _ (by simp [m4])) rfl heldBuf little_load
  let m5 : MState := ⟨{ m4.core.write .rax little with
    rip := entry + BitVec.ofNat 64 (12 + 2) }, M3⟩
  -- 5: mov [rbp-4], eax
  have rbp5 : m5.core.read .rbp = m.core.read .rsp - 8#64 := by simp [m5, m4, m3, rbp2]
  obtain ⟨M5, step5, stored5⟩ := stepOpt_store_reg_mk (exit := exit) (m := m5) (offset := 14)
    (len := 3) (sz := .d) (mm := Mem.ofReg .rbp none 0xfffffffc#32) (r := .rax)
    (width := 4) (value := little) loaded3 rfl (by decide) (by decide +kernel)
    (addr12 _ _ rbp5) rfl (by simp [m5, Sz.read, little])
    (stored2.permitted (stored0.permitted (perm_sub writable (by omega) (by omega) (by omega))))
  let m6 : MState := ⟨{ m5.core with rip := entry + BitVec.ofNat 64 (14 + 3) }, M5⟩
  have loaded6 : Loaded M5 entry Rule.get4.bytes :=
    loaded3.of_stored stored5 (by simp only [codeLen, length_leBytes]; omega)
  -- 6: mov eax, [rbp-4]
  have held6 : HoldsLE M5 ((m.core.read .rsp).toNat - 12) 4 little :=
    HoldsLE.of_stored_self stored5
      (stored2.permitted (stored0.permitted (perm_sub readable (by omega) (by omega) (by omega))))
  have step6 := stepOpt_load_mk (exit := exit) (m := m6) (offset := 17) (len := 3) (sz := .d)
    (r := .rax) (mm := Mem.ofReg .rbp none 0xfffffffc#32) (width := 4) (value := little)
    (result := little) loaded6 rfl (by decide) (by decide +kernel)
    (addr12 _ _ (by simp [m6, rbp5])) rfl held6 little_load
  let m7 : MState := ⟨{ m6.core.write .rax little with
    rip := entry + BitVec.ofNat 64 (17 + 3) }, M5⟩
  -- 7: bswap eax
  have step7 := stepOpt_bswap_mk (exit := exit) (m := m7) (offset := 20) (len := 2) (sz := .d)
    (dst := .rax) (result := big) loaded6 rfl (by decide) (by decide +kernel)
    (by simp [m7, Sz.read, byteSwap, little, big, swap_pack])
  let m8 : MState := ⟨{ m7.core.write .rax big with
    rip := entry + BitVec.ofNat 64 (20 + 2) }, M5⟩
  -- 8: pop rbp
  have rsp8 : m8.core.read .rsp = m.core.read .rsp - 8#64 := by simp [m8, m7, m6, m5, m4, m3, m2, m1]
  have held8 : HoldsLE M5 (m8.core.read .rsp).toNat 8 (m.core.read .rbp) := by
    rw [rsp8, sp8]
    have held : HoldsLE M1 ((m.core.read .rsp).toNat - 8) 8 (m.core.read .rbp) :=
      HoldsLE.of_stored_self stored0 (perm_sub readable (by omega) (by omega) (by omega))
    refine HoldsLE.of_stored_disjoint stored5 (HoldsLE.of_stored_disjoint stored2 held ?_) ?_
    · simp only [length_leBytes]; omega
    · simp only [length_leBytes]; omega
  have step8 := stepOpt_pop_mk (exit := exit) (m := m8) (offset := 22) (len := 1) (r := .rbp)
    (value := m.core.read .rbp) loaded6 rfl (by decide) (by decide +kernel) held8
  let m9 : MState := ⟨{ (m8.core.write .rsp (m8.core.read .rsp + 8#64)).write .rbp
    (m.core.read .rbp) with rip := entry + BitVec.ofNat 64 (22 + 1) }, M5⟩
  -- 9: ret
  have rsp9 : m9.core.read .rsp = m.core.read .rsp := by
    simp [m9, rsp8]
  have held9 : HoldsLE M5 (m9.core.read .rsp).toNat 8 exit := by
    rw [rsp9]
    refine HoldsLE.of_stored_disjoint stored5
      (HoldsLE.of_stored_disjoint stored2 (HoldsLE.of_stored_disjoint stored0 h.slot ?_) ?_) ?_
    all_goals simp only [length_leBytes]; omega
  have step9 := step_returned_ret_mk (exit := exit) (m := m9) (offset := 23) (len := 1)
    loaded6 rfl (by decide) (by decide +kernel) held9
  -- The trace, its accesses and the final state.
  have f0 : fetch m.memory m.core.rip.toNat = .decoded (.push .rbp) 1 :=
    fetch_at loaded rip0 (by decide) (by decide +kernel)
  have f1 : fetch m1.memory m1.core.rip.toNat = .decoded (.mov .q (.reg .rbp) .rsp) 3 :=
    fetch_at loaded1 rfl (by decide) (by decide +kernel)
  have f2 : fetch m2.memory m2.core.rip.toNat =
      .decoded (.mov .q (.mem (Mem.ofReg .rbp none 0xffffffe8#32)) .rdi) 4 :=
    fetch_at loaded1 rfl (by decide) (by decide +kernel)
  have f3 : fetch m3.memory m3.core.rip.toNat =
      .decoded (.load .q .rax (Mem.ofReg .rbp none 0xffffffe8#32)) 4 :=
    fetch_at loaded3 rfl (by decide) (by decide +kernel)
  have f4 : fetch m4.memory m4.core.rip.toNat = .decoded (.load .d .rax (Mem.ofReg .rax none 0#32)) 2 :=
    fetch_at loaded3 rfl (by decide) (by decide +kernel)
  have f5 : fetch m5.memory m5.core.rip.toNat =
      .decoded (.mov .d (.mem (Mem.ofReg .rbp none 0xfffffffc#32)) .rax) 3 :=
    fetch_at loaded3 rfl (by decide) (by decide +kernel)
  have f6 : fetch m6.memory m6.core.rip.toNat =
      .decoded (.load .d .rax (Mem.ofReg .rbp none 0xfffffffc#32)) 3 :=
    fetch_at loaded6 rfl (by decide) (by decide +kernel)
  have f7 : fetch m7.memory m7.core.rip.toNat = .decoded (.bswap .d .rax) 2 :=
    fetch_at loaded6 rfl (by decide) (by decide +kernel)
  have f8 : fetch m8.memory m8.core.rip.toNat = .decoded (.pop .rbp) 1 :=
    fetch_at loaded6 rfl (by decide) (by decide +kernel)
  have f9 : fetch m9.memory m9.core.rip.toNat = .decoded .ret 1 :=
    fetch_at loaded6 rfl (by decide) (by decide +kernel)
  have trace := ReturnsWithAccesses.next f0 step0 (ReturnsWithAccesses.next f1 step1
    (ReturnsWithAccesses.next f2 step2 (ReturnsWithAccesses.next f3 step3
    (ReturnsWithAccesses.next f4 step4 (ReturnsWithAccesses.next f5 step5
    (ReturnsWithAccesses.next f6 step6 (ReturnsWithAccesses.next f7 step7
    (ReturnsWithAccesses.next f8 step8 (ReturnsWithAccesses.ret f9 step9)))))))))
  have accesses : extAccesses (.push .rbp) m.core 1 ++
      (extAccesses (.mov .q (.reg .rbp) .rsp) m1.core 3 ++
      (extAccesses (.mov .q (.mem (Mem.ofReg .rbp none 0xffffffe8#32)) .rdi) m2.core 4 ++
      (extAccesses (.load .q .rax (Mem.ofReg .rbp none 0xffffffe8#32)) m3.core 4 ++
      (extAccesses (.load .d .rax (Mem.ofReg .rax none 0#32)) m4.core 2 ++
      (extAccesses (.mov .d (.mem (Mem.ofReg .rbp none 0xfffffffc#32)) .rax) m5.core 3 ++
      (extAccesses (.load .d .rax (Mem.ofReg .rbp none 0xfffffffc#32)) m6.core 3 ++
      (extAccesses (.bswap .d .rax) m7.core 2 ++
      (extAccesses (.pop .rbp) m8.core 1 ++ extAccesses .ret m9.core 1)))))))) =
      get4Accesses (m.core.read .rsp).toNat (m.core.read .rdi).toNat := by
    simp only [extAccesses, memEv, rmEv, pushEv, popEv, Sz.bytes, rsp8, rsp9, sp8,
      addr32 _ _ rbp2, addr32 m3.core _ (by simp [m3, rbp2]), reg_addr (s := m4.core)
        (reg := .rax) (v := m.core.read .rdi) _ (by simp [m4]), addr12 _ _ rbp5,
      addr12 m6.core _ (by simp [m6, rbp5]), get4Accesses, List.cons_append, List.nil_append]
  have final : ({ m9.core.write .rsp (m9.core.read .rsp + 8#64) with rip := exit } : State) =
      returnCore m exit .rax big := by
    rw [rsp9]
    simp only [m9, m8, m7, m6, m5, m4, m3, m2, m1, returnCore, State.write, State.mk.injEq,
      and_true]
    funext reg
    simp only [Silmaril.Machine.RegisterFile.write]
    by_cases hsp : reg = .rsp
    · simp [hsp]
    · by_cases hbp : reg = .rbp
      · simp [hbp, State.read]
      · by_cases hax : reg = .rax <;> simp [hsp, hbp, hax]
  rw [accesses, final] at trace
  refine ⟨M5, trace, ?_⟩
  have w0 := stored0.writesWithin (inside := InFrame .get4 m)
    (fun o ho => by simp only [length_leBytes] at ho; simp only [InFrame, Rule.frameSize]; omega)
  have w2 := stored2.writesWithin (inside := InFrame .get4 m)
    (fun o ho => by simp only [length_leBytes] at ho; simp only [InFrame, Rule.frameSize]; omega)
  have w5 := stored5.writesWithin (inside := InFrame .get4 m)
    (fun o ho => by simp only [length_leBytes] at ho; simp only [InFrame, Rule.frameSize]; omega)
  exact (w0.trans w2).trans w5

end Silmaril.Proofs.X86.FramedLeaf.Spill
