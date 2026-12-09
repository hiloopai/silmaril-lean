module

public import Silmaril.Libc.Ptmalloc.ReusedArena.Pinned.Defs
import Silmaril.X86.Ext.Semantics

/-! Proofs of the pinned `step` block simulation
(`Silmaril.Libc.Ptmalloc.ReusedArena.Pinned.Thms`). -/

public section

namespace Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned

open Silmaril.X86 Silmaril.X86.Ext
open Silmaril.Libc.Ptmalloc.ReusedArena
open Silmaril.Libc.Ptmalloc.ReusedArena.Pinned
open Silmaril.Process (Memory)

/-- The wrappers of the layered decoder add nothing to an `Ext` instruction. -/
theorem exec_base (i : Ext.Instr) (s : State) (m : Memory) (n : Nat) :
    Atomic9.exec (.open9 (.ext8 (.base i))) s m n = Ext.exec i s m n := rfl

/-! Generic forms first: stating them over an arbitrary operand keeps the kernel from
evaluating the concrete instruction. -/

theorem exec_loadQ (mm : Ext.Mem) (r : Reg) (s : State) (m : Memory) (n : Word)
    (hn : loadN m (mm.addr s (s.rip + BitVec.ofNat 64 7)) 8 = some n) :
    Ext.exec (.load .q r mm) s m 7 = .ok { (s.write r n) with rip := s.rip + BitVec.ofNat 64 7 } m := by
  have hb : BitVec.setWidth Sz.q.bits n = n := BitVec.setWidth_eq n
  simp only [Ext.exec, readRM, Sz.bytes, hn, Option.map, hb, Sz.write_q, retire]

theorem exec_cmpQ (mm : Ext.Mem) (r : Reg) (s : State) (m : Memory) (c : Word)
    (hc : loadN m (mm.addr s (s.rip + BitVec.ofNat 64 7)) 8 = some c) :
    Ext.exec (.aluR .q .cmp r (.mem mm)) s m 7 =
      .ok { s with flags := subFlagsN (s.read r) c, rip := s.rip + BitVec.ofNat 64 7 } m := by
  have hb : BitVec.setWidth Sz.q.bits c = c := BitVec.setWidth_eq c
  simp only [Ext.exec, aluStepR, readRM, Sz.bytes, hc, Option.map, hb, ite_true, Sz.read_q, retire]
  rfl

theorem exec_jne (rel : BitVec 32) (s : State) (m : Memory) (x c : Word)
    (fl : s.flags = subFlagsN x c) :
    Ext.exec (.jcc .ne rel) s m 6 =
      .ok { s with rip := if x = c then s.rip + BitVec.ofNat 64 6
        else s.rip + BitVec.ofNat 64 6 + rel.signExtend 64 } m := by
  have z : Cond.eval (subFlagsN x c) .ne = some (!(x - c == 0#64)) := rfl
  simp only [Ext.exec, fl, z]
  by_cases e : x = c
  · have eq : (x - c == 0#64) = true := by rw [e, BitVec.sub_self]; exact beq_self_eq_true _
    rw [eq, ite_eq_left e]
    rfl
  · have ne : (x - c == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      exact e (by rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add] at h; exact h)
    rw [ne, ite_eq_right e]
    rfl

/-! The pinned addresses. -/

private theorem k_cursor : BitVec.ofNat 64 (stepAddr + 7) +
    (7#64 + (0#64 + (0x160bef#32 : BitVec 32).signExtend 64)) = BitVec.ofNat 64 cursorAddr := by
  decide

private theorem k_head : BitVec.ofNat 64 (stepAddr + 14) +
    (6#64 + (0xfffffec6#32 : BitVec 32).signExtend 64) = BitVec.ofNat 64 headAddr := by
  decide

private theorem k_avoid : BitVec.ofNat 64 (stepAddr + 14) + 6#64 = BitVec.ofNat 64 avoidAddr := by
  decide

private theorem k_7 : BitVec.ofNat 64 stepAddr + 7#64 = BitVec.ofNat 64 (stepAddr + 7) := by
  decide

private theorem k_14 : BitVec.ofNat 64 stepAddr + (7#64 + 7#64) = BitVec.ofNat 64 (stepAddr + 14) := by
  decide

/-! The three instructions. -/

theorem exec_loadNext (s : State) (m : Memory) (n : Word)
    (hn : loadN m (s.read .rbx + 0x870#64) 8 = some n) :
    Atomic9.exec loadNext s m 7 = .ok { (s.write .rbx n) with rip := s.rip + 7#64 } m := by
  have ea : (⟨.reg .rbx, none, 0x870#32, fun _ => rfl⟩ : Ext.Mem).addr s (s.rip + BitVec.ofNat 64 7) =
      s.read .rbx + 0x870#64 := by
    simp only [Mem.addr, Base.value, Option.map, Option.getD, BitVec.add_zero]; rfl
  rw [← ea] at hn
  rw [loadNext, exec_base, exec_loadQ _ _ s m n hn]

theorem exec_cmpCursor (base : Word) (s : State) (m : Memory) (c : Word)
    (rip : s.rip = base + BitVec.ofNat 64 (stepAddr + 7))
    (hc : loadN m (base + BitVec.ofNat 64 cursorAddr) 8 = some c) :
    Atomic9.exec cmpCursor s m 7 =
      .ok { s with flags := subFlagsN (s.read .rbx) c, rip := s.rip + 7#64 } m := by
  have ea : (⟨.rip, none, 0x160bef#32, fun _ => rfl⟩ : Ext.Mem).addr s (s.rip + BitVec.ofNat 64 7) =
      base + BitVec.ofNat 64 cursorAddr := by
    simp only [Mem.addr, Base.value, Option.map, Option.getD]
    rw [rip, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, k_cursor]
  rw [← ea] at hc
  rw [cmpCursor, exec_base, exec_cmpQ _ _ s m c hc]

theorem exec_jneHead (base : Word) (s : State) (m : Memory) (x c : Word)
    (rip : s.rip = base + BitVec.ofNat 64 (stepAddr + 14)) (fl : s.flags = subFlagsN x c) :
    Atomic9.exec jneHead s m 6 =
      .ok { s with rip := base + BitVec.ofNat 64 (if x = c then avoidAddr else headAddr) } m := by
  rw [jneHead, exec_base, exec_jne _ s m x c fl, rip]
  by_cases e : x = c
  · rw [ite_eq_left e, ite_eq_left e, BitVec.add_assoc, k_avoid]
  · rw [ite_eq_right e, ite_eq_right e, BitVec.add_assoc, BitVec.add_assoc, k_head]

theorem andThen_ok (s : State) (m : Memory) (f : State → Memory → Ext.Result) :
    andThen (.ok s m) f = f s m := rfl

theorem stepRun_eq (base : Word) (s : State) (m : Memory) (n c : Word)
    (rip : s.rip = base + BitVec.ofNat 64 stepAddr)
    (hn : loadN m (s.read .rbx + 0x870#64) 8 = some n)
    (hc : loadN m (base + BitVec.ofNat 64 cursorAddr) 8 = some c) :
    stepRun s m =
      .ok (stepPost s n c (base + BitVec.ofNat 64 (if n = c then avoidAddr else headAddr))) m := by
  have r1 : ({ (s.write .rbx n) with rip := s.rip + 7#64 } : State).rip =
      base + BitVec.ofNat 64 (stepAddr + 7) := by
    show s.rip + 7#64 = _; rw [rip, BitVec.add_assoc, k_7]
  have r2 : ({ (s.write .rbx n) with flags := subFlagsN n c, rip := s.rip + 7#64 + 7#64 } : State).rip =
      base + BitVec.ofNat 64 (stepAddr + 14) := by
    show s.rip + 7#64 + 7#64 = _; rw [rip, BitVec.add_assoc, BitVec.add_assoc, k_14]
  have rb : ({ (s.write .rbx n) with rip := s.rip + 7#64 } : State).read .rbx = n :=
    State.read_write_same s .rbx n
  unfold stepRun
  rw [exec_loadNext s m n hn, andThen_ok, exec_cmpCursor base _ m c r1 hc, andThen_ok, rb,
    exec_jneHead base _ m n c r2 rfl]
  rfl

theorem step_refines (av : Addr) (base : Word) (s : State) (m : Memory) (n c : Word)
    (rip : s.rip = base + BitVec.ofNat 64 stepAddr)
    (hn : loadN m (s.read .rbx + 0x870#64) 8 = some n)
    (hc : loadN m (base + BitVec.ofNat 64 cursorAddr) 8 = some c) :
    ∃ p : Pc, (block av (.step, (s.read .rbx).toNat)).Runs
        [⟨.next (s.read .rbx).toNat, n.toNat⟩, ⟨.cursor, c.toNat⟩] (.inl (p, n.toNat)) ∧
      stepRun s m = .ok (stepPost s n c (base + BitVec.ofNat 64 (pcAddr p))) m := by
  rw [stepRun_eq base s m n c rip hn hc]
  by_cases e : n = c
  · refine ⟨.avoid, ?_, by rw [ite_eq_left e]; rfl⟩
    have e' : n.toNat = c.toNat := congrArg BitVec.toNat e
    exact .vis (.vis (by simp only [e', ite_true]; exact .ret _))
  · refine ⟨.head, ?_, by rw [ite_eq_right e]; rfl⟩
    have e' : n.toNat ≠ c.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
    exact .vis (.vis (by simp only [e', ite_false]; exact .ret _))

theorem next_footprint (a : Word) (h : a.toNat + nextOff < 2 ^ 64) :
    ((a + 0x870#64).toNat, 8) = (Req.next a.toNat).footprint cursorAddr := by
  simp only [Req.footprint, nextOff] at h ⊢
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 0x870 < 2 ^ 64 by decide), Nat.mod_eq_of_lt h]

end Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned
