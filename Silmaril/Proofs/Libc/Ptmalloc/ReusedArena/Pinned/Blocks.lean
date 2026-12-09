module

public import Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned.Instr
import Silmaril.X86.Ext.Semantics

/-! Proofs of the pinned `head` and `avoid` block outcomes
(`Silmaril.Libc.Ptmalloc.ReusedArena.Pinned.Thms`). -/

public section

namespace Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned

open Silmaril.X86 Silmaril.X86.Ext
open Silmaril.Libc.Ptmalloc.ReusedArena
open Silmaril.Libc.Ptmalloc.ReusedArena.Pinned
open Silmaril.Process (Memory)

/-! ## Program-point arithmetic -/

theorem rip2 (base a b d : Word) (h : a + b = d) : base + a + b = base + d := by
  rw [← h]; simp only [BitVec.add_assoc]

theorem rip3 (base a b c d : Word) (h : a + b + c = d) : base + a + b + c = base + d := by
  rw [← h]; simp only [BitVec.add_assoc]

theorem rip4 (base a b c d e : Word) (h : a + b + c + d = e) :
    base + a + b + c + d = base + e := by
  rw [← h]; simp only [BitVec.add_assoc]

/-! ## Register reads through the updates the blocks make -/

@[simp] theorem read_rip (s : State) (x : Word) (r : Reg) : ({ s with rip := x } : State).read r = s.read r :=
  rfl

@[simp] theorem read_flags_rip (s : State) (f : Flags) (x : Word) (r : Reg) :
    ({ s with flags := f, rip := x } : State).read r = s.read r := rfl

theorem read_eax_other (s : State) (v : BitVec Sz.d.bits) (r : Reg) (h : r ≠ .rax) :
    (Sz.d.write s .rax v).read r = s.read r :=
  Sz.read_write_other .d s .rax r v h

theorem dread_rip (s : State) (x : Word) (r : Reg) :
    Sz.d.read ({ s with rip := x } : State) r = Sz.d.read s r := rfl

theorem dread_flags_rip (s : State) (f : Flags) (x : Word) (r : Reg) :
    Sz.d.read ({ s with flags := f, rip := x } : State) r = Sz.d.read s r := rfl

theorem dread_eax_other (s : State) (v : BitVec Sz.d.bits) (r : Reg) (h : r ≠ .rax) :
    Sz.d.read (Sz.d.write s .rax v) r = Sz.d.read s r := by
  simp only [Sz.read, read_eax_other s v r h]

/-! ## `head` -/

/-- After `mov eax, ecx` with `ecx = 0`. -/
theorem head_mov (s : State) (m : Memory) (ecx : Sz.d.read s .rcx = 0) :
    Atomic9.exec movAcc s m 2 =
      .ok { Sz.d.write s .rax 0 with rip := s.rip + 2#64 } m := by
  rw [exec_movAcc, ecx]

/-- The state after a successful trylock from `s`. -/
@[expose] def cxFree (s : State) (w : Word) : State :=
  { s with flags := subFlagsN (0#32) (w.setWidth 32), rip := s.rip + 4#64 }

/-- The state after a failed trylock from `s`: the old word in `eax`. -/
@[expose] def cxBusy (s : State) (w : Word) : State :=
  { Sz.d.write s .rax (w.setWidth 32) with flags := subFlagsN (0#32) (w.setWidth 32),
                                           rip := s.rip + 4#64 }

theorem cxFree_read (s : State) (w : Word) (r : Reg) : (cxFree s w).read r = s.read r := rfl

theorem cxFree_dread (s : State) (w : Word) (r : Reg) :
    Sz.d.read (cxFree s w) r = Sz.d.read s r := rfl

theorem cxBusy_read (s : State) (w : Word) (r : Reg) :
    (cxBusy s w).read r = (Sz.d.write s .rax (w.setWidth 32)).read r := rfl

theorem cxBusy_dread (s : State) (w : Word) (r : Reg) :
    Sz.d.read (cxBusy s w) r = Sz.d.read (Sz.d.write s .rax (w.setWidth 32)) r := rfl

/-- The trylock with `eax = 0`: the closed form, by outcome. -/
theorem head_cx_free (s : State) (m m' : Memory) (w : Word) (eax : Sz.d.read s .rax = 0)
    (edx : Sz.d.read s .rdx = 1) (hw : loadN m (s.read .rbx) 4 = some w)
    (free : w.setWidth 32 = 0) (hs : storeN m (s.read .rbx) 4 1#64 = some m') :
    Atomic9.exec cmpxchgLock s m 4 = .ok (cxFree s w) m' := by
  have he : Sz.d.read s .rax = w.setWidth Sz.d.bits := by rw [eax]; exact free.symm
  have one : ((Sz.d.read s .rdx).setWidth 64 : Word) = 1#64 := by rw [edx]; decide
  rw [exec_cmpxchgLock_eq s m w hw he, one, hs, eax]
  rfl

theorem head_cx_busy (s : State) (m m' : Memory) (w : Word) (eax : Sz.d.read s .rax = 0)
    (hw : loadN m (s.read .rbx) 4 = some w) (busy : w.setWidth 32 ≠ 0)
    (hs : storeN m (s.read .rbx) 4 ((w.setWidth 32).setWidth 64) = some m') :
    Atomic9.exec cmpxchgLock s m 4 = .ok (cxBusy s w) m' := by
  have he : Sz.d.read s .rax ≠ w.setWidth Sz.d.bits := by
    rw [eax]; exact fun h => busy h.symm
  rw [exec_cmpxchgLock_ne s m w hw he]
  rw [show ((w.setWidth Sz.d.bits).setWidth 64 : Word) = (w.setWidth 32).setWidth 64 from rfl, hs,
    eax]
  rfl

theorem head_jne (base : Word) (s : State) (m : Memory) (x : BitVec 32)
    (rip : s.rip = base + BitVec.ofNat 64 0xaa44b) (fl : s.flags = subFlagsN (0#32) x) :
    Atomic9.exec jneStep s m 6 =
      .ok { s with rip := base + BitVec.ofNat 64 (if x = 0 then outAddr else stepAddr) } m := by
  have hv := eval_ne (0#32) x
  rw [← fl] at hv
  rw [jneStep, exec_base, exec_jcc _ _ s m 6 _ hv, rip]
  by_cases e : x = 0
  · have d : decide ((0#32 : BitVec 32) ≠ x) = false := by subst e; decide
    rw [d, ite_eq_left e]
    simp only [Bool.false_eq_true, ite_false]
    rw [rip2 base _ _ (BitVec.ofNat 64 outAddr) (by decide)]
  · have d : decide ((0#32 : BitVec 32) ≠ x) = true := decide_eq_true (fun h => e h.symm)
    rw [d, ite_eq_right e]
    simp only [ite_true]
    rw [rip3 base _ _ _ (BitVec.ofNat 64 stepAddr) (by decide)]

/-- The state after `mov eax, ecx` with `ecx = 0`. -/
@[expose] def afterMov (s : State) : State := { Sz.d.write s .rax 0 with rip := s.rip + 2#64 }

theorem afterMov_read (s : State) (r : Reg) (h : r ≠ .rax) : (afterMov s).read r = s.read r :=
  read_eax_other s 0 r h

theorem afterMov_eax (s : State) : Sz.d.read (afterMov s) .rax = 0 := Sz.read_write .d s .rax 0

theorem afterMov_dread (s : State) (r : Reg) (h : r ≠ .rax) :
    Sz.d.read (afterMov s) r = Sz.d.read s r := by
  simp only [Sz.read, afterMov_read s r h]

theorem afterMov_rip (base : Word) (s : State) (rip : s.rip = base + BitVec.ofNat 64 headAddr) :
    (afterMov s).rip + 4#64 = base + BitVec.ofNat 64 0xaa44b := by
  show s.rip + 2#64 + 4#64 = _
  rw [rip]; exact rip3 base _ _ _ _ (by decide)

theorem head_acquired (av : Addr) (base : Word) (s : State) (m m' : Memory) (w : Word)
    (rip : s.rip = base + BitVec.ofNat 64 headAddr)
    (ecx : Sz.d.read s .rcx = 0) (edx : Sz.d.read s .rdx = 1)
    (hw : loadN m (s.read .rbx) 4 = some w) (free : w.setWidth 32 = 0)
    (hs : storeN m (s.read .rbx) 4 1#64 = some m') :
    (block av (.head, (s.read .rbx).toNat)).Runs [⟨.trylock (s.read .rbx).toNat, true⟩]
        (.inr (.acquired (s.read .rbx).toNat)) ∧
      ∃ s', headRun s m = .ok s' m' ∧ s'.rip = base + BitVec.ofNat 64 outAddr ∧
        Sz.d.read s' .rax = 0 ∧ ∀ r, r ≠ .rax → s'.read r = s.read r := by
  refine ⟨.vis (.ret _), ?_⟩
  have rb := afterMov_read s .rbx (by decide)
  have cx := head_cx_free (afterMov s) m m' w (afterMov_eax s)
    (by rw [afterMov_dread s .rdx (by decide)]; exact edx) (by rw [rb]; exact hw)
    free (by rw [rb]; exact hs)
  have jn := head_jne base (cxFree (afterMov s) w) m' (w.setWidth 32) (afterMov_rip base s rip) rfl
  rw [ite_eq_left free] at jn
  refine ⟨{ cxFree (afterMov s) w with rip := base + BitVec.ofNat 64 outAddr }, ?_, rfl, ?_, ?_⟩
  · unfold headRun
    rw [head_mov s m ecx, andThen_ok]
    change andThen (Atomic9.exec cmpxchgLock (afterMov s) m 4) _ = _
    rw [cx, andThen_ok]
    exact jn
  · rw [dread_rip, cxFree_dread]; exact afterMov_eax s
  · intro r hr; rw [read_rip, cxFree_read]; exact afterMov_read s r hr

theorem head_failed (av : Addr) (base : Word) (s : State) (m m' : Memory) (w : Word)
    (rip : s.rip = base + BitVec.ofNat 64 headAddr) (ecx : Sz.d.read s .rcx = 0)
    (hw : loadN m (s.read .rbx) 4 = some w) (busy : w.setWidth 32 ≠ 0)
    (hs : storeN m (s.read .rbx) 4 ((w.setWidth 32).setWidth 64) = some m') :
    (block av (.head, (s.read .rbx).toNat)).Runs [⟨.trylock (s.read .rbx).toNat, false⟩]
        (.inl (.step, (s.read .rbx).toNat)) ∧
      ∃ s', headRun s m = .ok s' m' ∧ s'.rip = base + BitVec.ofNat 64 stepAddr ∧
        Sz.d.read s' .rax = w.setWidth 32 ∧ ∀ r, r ≠ .rax → s'.read r = s.read r := by
  refine ⟨.vis (.ret _), ?_⟩
  have rb := afterMov_read s .rbx (by decide)
  have cx := head_cx_busy (afterMov s) m m' w (afterMov_eax s) (by rw [rb]; exact hw) busy
    (by rw [rb]; exact hs)
  have jn := head_jne base (cxBusy (afterMov s) w) m' (w.setWidth 32) (afterMov_rip base s rip) rfl
  rw [ite_eq_right busy] at jn
  refine ⟨{ cxBusy (afterMov s) w with rip := base + BitVec.ofNat 64 stepAddr }, ?_, rfl, ?_, ?_⟩
  · unfold headRun
    rw [head_mov s m ecx, andThen_ok]
    change andThen (Atomic9.exec cmpxchgLock (afterMov s) m 4) _ = _
    rw [cx, andThen_ok]
    exact jn
  · rw [dread_rip, cxBusy_dread]; exact Sz.read_write .d (afterMov s) .rax (w.setWidth 32)
  · intro r hr
    rw [read_rip, cxBusy_read]
    exact (read_eax_other (afterMov s) (w.setWidth 32) r hr).trans (afterMov_read s r hr)

/-! ## `avoid` and the skip -/

/-- The state after the `avoid` block: at the skip when `rbx` is the arena to avoid, otherwise at
`wait`. -/
@[expose] def avoidPost (base : Word) (s : State) : State :=
  { s with flags := subFlagsN (s.read .r12) (s.read .rbx),
           rip := base + BitVec.ofNat 64 (if s.read .r12 = s.read .rbx then skipAddr else waitAddr) }

theorem avoid_branch (base : Word) (s : State) (m : Memory)
    (rip : s.rip = base + BitVec.ofNat 64 avoidAddr) :
    avoidRun s m = .ok (avoidPost base s) m := by
  have hv := eval_e (s.read .r12) (s.read .rbx)
  unfold avoidRun
  rw [exec_cmpAvoid, andThen_ok, jeSkip, exec_base,
    exec_jcc _ _ _ m 6 _ hv]
  show Ext.Result.ok { s with flags := _, rip := if _ then s.rip + 3#64 + _ + _ else _ } m = _
  rw [rip]
  unfold avoidPost
  by_cases e : s.read .r12 = s.read .rbx
  · rw [decide_eq_true e, ite_eq_left e]
    simp only [ite_true]
    rw [rip4 base _ _ _ _ (BitVec.ofNat 64 skipAddr) (by decide)]
  · rw [decide_eq_false e, ite_eq_right e]
    simp only [Bool.false_eq_true, ite_false]
    rw [rip3 base _ _ _ (BitVec.ofNat 64 waitAddr) (by decide)]

theorem skip_run (base : Word) (s : State) (m : Memory) (n : Word)
    (rip : s.rip = base + BitVec.ofNat 64 skipAddr)
    (hn : loadN m (s.read .r12 + 0x870#64) 8 = some n) :
    skipRun s m = .ok { (s.write .rbx n) with rip := base + BitVec.ofNat 64 waitAddr } m := by
  unfold skipRun
  rw [exec_loadAvoidNext s m n hn, andThen_ok, exec_jmpWait]
  show Ext.Result.ok { (s.write .rbx n) with rip := s.rip + 8#64 + 5#64 + _ } m = _
  rw [rip, rip4 base _ _ _ _ (BitVec.ofNat 64 waitAddr) (by decide)]

theorem avoidPost_read (base : Word) (s : State) (r : Reg) : (avoidPost base s).read r = s.read r :=
  rfl

theorem avoid_keep (av : Addr) (base : Word) (s : State) (m : Memory)
    (rip : s.rip = base + BitVec.ofNat 64 avoidAddr) (r12 : (s.read .r12).toNat = av)
    (ne : s.read .rbx ≠ s.read .r12) :
    (block av (.avoid, (s.read .rbx).toNat)).Runs [] (.inl (.wait, (s.read .rbx).toNat)) ∧
      ∃ s', avoidRun s m = .ok s' m ∧ s'.rip = base + BitVec.ofNat 64 waitAddr ∧
        ∀ r, s'.read r = s.read r := by
  have ne' : ¬ (s.read .rbx).toNat = av := by
    rw [← r12]; exact fun h => ne (BitVec.eq_of_toNat_eq h)
  refine ⟨?_, avoidPost base s, avoid_branch base s m rip, ?_, avoidPost_read base s⟩
  · show Tree.Runs (if (s.read .rbx).toNat = av then _ else _) _ _
    rw [ite_eq_right ne']
    exact .ret _
  · show base + BitVec.ofNat 64 (if s.read .r12 = s.read .rbx then skipAddr else waitAddr) = _
    rw [ite_eq_right (fun h => ne h.symm)]

theorem avoid_skip (av : Addr) (base : Word) (s : State) (m₁ m₂ : Memory) (n : Word)
    (rip : s.rip = base + BitVec.ofNat 64 avoidAddr) (r12 : (s.read .r12).toNat = av)
    (eq : s.read .rbx = s.read .r12) (hn : loadN m₂ (s.read .r12 + 0x870#64) 8 = some n) :
    (block av (.avoid, (s.read .rbx).toNat)).Runs [⟨.next (s.read .rbx).toNat, n.toNat⟩]
        (.inl (.wait, n.toNat)) ∧
      ∃ s₁ s', avoidRun s m₁ = .ok s₁ m₁ ∧ s₁.rip = base + BitVec.ofNat 64 skipAddr ∧
        skipRun s₁ m₂ = .ok s' m₂ ∧ s'.rip = base + BitVec.ofNat 64 waitAddr ∧
        s'.read .rbx = n ∧ ∀ r, r ≠ .rbx → s'.read r = s.read r := by
  have eq' : (s.read .rbx).toNat = av := by rw [eq]; exact r12
  have r1 : (avoidPost base s).rip = base + BitVec.ofNat 64 skipAddr := by
    show base + BitVec.ofNat 64 (if s.read .r12 = s.read .rbx then skipAddr else waitAddr) = _
    rw [ite_eq_left eq.symm]
  have hn' : loadN m₂ ((avoidPost base s).read .r12 + 0x870#64) 8 = some n := by
    rw [avoidPost_read]; exact hn
  refine ⟨?_, avoidPost base s, _, avoid_branch base s m₁ rip, r1, skip_run base _ m₂ n r1 hn',
    rfl, ?_, fun r hr => ?_⟩
  · show Tree.Runs (if (s.read .rbx).toNat = av then _ else _) _ _
    rw [ite_eq_left eq']
    exact .vis (.ret _)
  · rw [read_rip, State.read_write_same]
  · rw [read_rip, State.read_write_other _ _ _ _ hr, avoidPost_read]

end Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned
