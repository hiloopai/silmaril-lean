module

public import Silmaril.Libc.Ptmalloc.ReusedArena.Pinned.Defs
public import Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned.Step
import Silmaril.X86.Ext.Semantics

/-! Closed forms of the pinned scan's instructions (`head`, `avoid`, skip), for the block and
scan simulations (`Silmaril.Libc.Ptmalloc.ReusedArena.Pinned.Thms`, `….Pinned.Scan.Thms`). -/

public section

namespace Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned

open Silmaril.X86 Silmaril.X86.Ext
open Silmaril.Libc.Ptmalloc.ReusedArena
open Silmaril.Libc.Ptmalloc.ReusedArena.Pinned
open Silmaril.Process (Memory)

/-! ## Generic forms -/

theorem exec_jcc (c : Cond) (rel : BitVec 32) (s : State) (m : Memory) (len : Nat) (v : Bool)
    (hv : c.eval s.flags = some v) :
    Ext.exec (.jcc c rel) s m len =
      .ok { s with rip := if v then s.rip + BitVec.ofNat 64 len + rel.signExtend 64
        else s.rip + BitVec.ofNat 64 len } m := by
  cases v <;> simp only [Ext.exec, hv] <;> rfl

theorem eval_ne {n : Nat} (x y : BitVec n) :
    Cond.eval (subFlagsN x y) .ne = some (decide (x ≠ y)) := by
  have z : Cond.eval (subFlagsN x y) .ne = some (!(isZeroN (x - y))) := rfl
  rw [z]
  congr 1
  by_cases e : x = y
  · subst e; simp [isZeroN]
  · have : x - y ≠ 0#n := fun h => e (by rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add] at h; exact h)
    simp [isZeroN, e, this]

theorem eval_e {n : Nat} (x y : BitVec n) :
    Cond.eval (subFlagsN x y) .e = some (decide (x = y)) := by
  have z : Cond.eval (subFlagsN x y) .e = some (isZeroN (x - y)) := rfl
  rw [z]
  congr 1
  by_cases e : x = y
  · subst e; simp [isZeroN]
  · have : x - y ≠ 0#n := fun h => e (by rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add] at h; exact h)
    simp [isZeroN, e, this]

theorem exec_loadQ_len (mm : Ext.Mem) (r : Reg) (s : State) (m : Memory) (len : Nat) (n : Word)
    (hn : loadN m (mm.addr s (s.rip + BitVec.ofNat 64 len)) 8 = some n) :
    Ext.exec (.load .q r mm) s m len =
      .ok { (s.write r n) with rip := s.rip + BitVec.ofNat 64 len } m := by
  have hb : BitVec.setWidth Sz.q.bits n = n := BitVec.setWidth_eq n
  simp only [Ext.exec, readRM, Sz.bytes, hn, Option.map, hb, Sz.write_q, retire]

theorem exec_loadQ_none (mm : Ext.Mem) (r : Reg) (s : State) (m : Memory) (len : Nat)
    (hn : loadN m (mm.addr s (s.rip + BitVec.ofNat 64 len)) 8 = none) :
    Ext.exec (.load .q r mm) s m len = .dataFault := by
  simp only [Ext.exec, readRM, Sz.bytes, hn, Option.map, retire]

theorem exec_cmpQ_none (mm : Ext.Mem) (r : Reg) (s : State) (m : Memory) (len : Nat)
    (hn : loadN m (mm.addr s (s.rip + BitVec.ofNat 64 len)) 8 = none) :
    Ext.exec (.aluR .q .cmp r (.mem mm)) s m len = .dataFault := by
  simp only [Ext.exec, aluStepR, readRM, Sz.bytes, hn, Option.map, retire]

/-! ## `head` -/

theorem exec_movAcc (s : State) (m : Memory) :
    Atomic9.exec movAcc s m 2 =
      .ok { Sz.d.write s .rax (Sz.d.read s .rcx) with rip := s.rip + 2#64 } m := rfl

theorem rbx_addr (s : State) (next : Word) :
    (⟨.reg .rbx, none, 0#32, fun _ => rfl⟩ : Ext.Mem).addr s next = s.read .rbx := by
  have z : (0#32 : BitVec 32).signExtend 64 = 0#64 := by decide
  simp only [Mem.addr, Base.value, Option.map, Option.getD, z, BitVec.add_zero]

theorem exec_cmpxchgLock_none (s : State) (m : Memory) (hw : loadN m (s.read .rbx) 4 = none) :
    Atomic9.exec cmpxchgLock s m 4 = .dataFault := by
  have ea := rbx_addr s (s.rip + BitVec.ofNat 64 4)
  simp only [cmpxchgLock, Atomic9.exec, Atomic9.execNew, Atomic9.cmpxchgStep, readRM, ea,
    Sz.bytes, hw, Option.map, retire]

/-- The `lock cmpxchg` when the dword at `rbx` equals `eax`: `edx` is stored. -/
theorem exec_cmpxchgLock_eq (s : State) (m : Memory) (w : Word)
    (hw : loadN m (s.read .rbx) 4 = some w) (he : Sz.d.read s .rax = w.setWidth Sz.d.bits) :
    Atomic9.exec cmpxchgLock s m 4 =
      match storeN m (s.read .rbx) 4 ((Sz.d.read s .rdx).setWidth 64) with
      | some m' =>
        .ok { s with flags := subFlagsN (Sz.d.read s .rax) (w.setWidth Sz.d.bits),
                     rip := s.rip + 4#64 } m'
      | none => .dataFault := by
  have ea := rbx_addr s (s.rip + BitVec.ofNat 64 4)
  simp only [cmpxchgLock, Atomic9.exec, Atomic9.execNew, Atomic9.cmpxchgStep, readRM, ea,
    Sz.bytes, hw, Option.map, he, ite_true, writeRM]
  cases storeN m (s.read .rbx) 4 ((Sz.d.read s .rdx).setWidth 64) <;> rfl

/-- The `lock cmpxchg` when the dword at `rbx` differs from `eax`: the old value is written
back and goes into `eax`. -/
theorem exec_cmpxchgLock_ne (s : State) (m : Memory) (w : Word)
    (hw : loadN m (s.read .rbx) 4 = some w) (he : Sz.d.read s .rax ≠ w.setWidth Sz.d.bits) :
    Atomic9.exec cmpxchgLock s m 4 =
      match storeN m (s.read .rbx) 4 ((w.setWidth Sz.d.bits).setWidth 64) with
      | some m' =>
        .ok { Sz.d.write s .rax (w.setWidth Sz.d.bits) with
              flags := subFlagsN (Sz.d.read s .rax) (w.setWidth Sz.d.bits),
              rip := s.rip + 4#64 } m'
      | none => .dataFault := by
  have ea := rbx_addr s (s.rip + BitVec.ofNat 64 4)
  simp only [cmpxchgLock, Atomic9.exec, Atomic9.execNew, Atomic9.cmpxchgStep, readRM, ea,
    Sz.bytes, hw, Option.map, he, ite_false]
  cases storeN m (s.read .rbx) 4 ((w.setWidth Sz.d.bits).setWidth 64) <;> rfl

/-! ## `avoid` and the skip -/

theorem exec_cmpAvoid (s : State) (m : Memory) :
    Atomic9.exec cmpAvoid s m 3 =
      .ok { s with flags := subFlagsN (s.read .r12) (s.read .rbx), rip := s.rip + 3#64 } m := by
  simp only [cmpAvoid, exec_base, Ext.exec, aluStep, readRM, ite_true, Sz.read_q, retire]
  rfl

theorem avoidNext_addr (s : State) :
    (⟨.reg .r12, none, 0x870#32, fun _ => rfl⟩ : Ext.Mem).addr s (s.rip + BitVec.ofNat 64 8) =
      s.read .r12 + 0x870#64 := by
  simp only [Mem.addr, Base.value, Option.map, Option.getD, BitVec.add_zero]; rfl

theorem exec_loadAvoidNext (s : State) (m : Memory) (n : Word)
    (hn : loadN m (s.read .r12 + 0x870#64) 8 = some n) :
    Atomic9.exec loadAvoidNext s m 8 = .ok { (s.write .rbx n) with rip := s.rip + 8#64 } m := by
  rw [← avoidNext_addr] at hn
  rw [loadAvoidNext, exec_base, exec_loadQ_len _ _ s m 8 n hn]

theorem exec_loadAvoidNext_none (s : State) (m : Memory)
    (hn : loadN m (s.read .r12 + 0x870#64) 8 = none) :
    Atomic9.exec loadAvoidNext s m 8 = .dataFault := by
  rw [← avoidNext_addr] at hn
  rw [loadAvoidNext, exec_base, exec_loadQ_none _ _ s m 8 hn]

theorem exec_jmpWait (s : State) (m : Memory) :
    Atomic9.exec jmpWait s m 5 =
      .ok { s with rip := s.rip + 5#64 + (0xfffffd53#32 : BitVec 32).signExtend 64 } m := rfl

/-! ## The `step` block's faults -/

theorem exec_loadNext_none (s : State) (m : Memory)
    (hn : loadN m (s.read .rbx + 0x870#64) 8 = none) :
    Atomic9.exec loadNext s m 7 = .dataFault := by
  have ea : (⟨.reg .rbx, none, 0x870#32, fun _ => rfl⟩ : Ext.Mem).addr s
      (s.rip + BitVec.ofNat 64 7) = s.read .rbx + 0x870#64 := by
    simp only [Mem.addr, Base.value, Option.map, Option.getD, BitVec.add_zero]; rfl
  rw [← ea] at hn
  rw [loadNext, exec_base, exec_loadQ_none _ _ s m 7 hn]

private theorem k_cursor' : BitVec.ofNat 64 (stepAddr + 7) +
    (7#64 + (0#64 + (0x160bef#32 : BitVec 32).signExtend 64)) = BitVec.ofNat 64 cursorAddr := by
  decide

theorem exec_cmpCursor_none (base : Word) (s : State) (m : Memory)
    (rip : s.rip = base + BitVec.ofNat 64 (stepAddr + 7))
    (hc : loadN m (base + BitVec.ofNat 64 cursorAddr) 8 = none) :
    Atomic9.exec cmpCursor s m 7 = .dataFault := by
  have ea : (⟨.rip, none, 0x160bef#32, fun _ => rfl⟩ : Ext.Mem).addr s
      (s.rip + BitVec.ofNat 64 7) = base + BitVec.ofNat 64 cursorAddr := by
    simp only [Mem.addr, Base.value, Option.map, Option.getD]
    rw [rip, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, k_cursor']
  rw [← ea] at hc
  rw [cmpCursor, exec_base, exec_cmpQ_none _ _ s m 7 hc]

end Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned
