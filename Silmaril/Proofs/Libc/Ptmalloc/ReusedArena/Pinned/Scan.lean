module

public import Silmaril.Libc.Ptmalloc.ReusedArena.Pinned.Scan.Defs
public import Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned.Blocks
import Silmaril.X86.Ext.Semantics

/-! Proofs of the instruction-level scan simulation
(`Silmaril.Libc.Ptmalloc.ReusedArena.Pinned.Scan.Thms`).

The simulation tracks, at every instruction boundary, the residual IR tree of the current block
(`Mid`). A machine step emits the IR accesses `emits` reads off; the residual advances by exactly
those accesses (`Tree.Steps`). At a block end the residual is `.ret`, and the machine is at the
entry of the IR's next state (`Corr`) or at `out:`. -/

public section

namespace Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned

open Silmaril.X86 Silmaril.X86.Ext
open Silmaril.Libc.Ptmalloc.ReusedArena
open Silmaril.Libc.Ptmalloc.ReusedArena.Pinned
open Silmaril.Process (Memory)

/-! ## Residual trees -/

/-- `t` makes the accesses `es` and continues as `t'`. -/
inductive Tree.Steps {α : Type} : Tree α → List Ev → Tree α → Prop where
  | refl (t : Tree α) : Tree.Steps t [] t
  | vis {r : Req} {k : r.Ans → Tree α} {x : r.Ans} {es : List Ev} {t' : Tree α} :
      Tree.Steps (k x) es t' → Tree.Steps (.vis r k) (⟨r, x⟩ :: es) t'

theorem Tree.Steps.trans {α : Type} {t t' t'' : Tree α} {es es' : List Ev}
    (h : Tree.Steps t es t') (h' : Tree.Steps t' es' t'') : Tree.Steps t (es ++ es') t'' := by
  induction h with
  | refl => exact h'
  | vis _ ih => exact .vis (ih h')

theorem Tree.Steps.runs {α : Type} {t : Tree α} {es : List Ev} {a : α}
    (h : Tree.Steps t es (.ret a)) : t.Runs es a := by
  generalize e : (Tree.ret a : Tree α) = t' at h
  induction h with
  | refl => subst e; exact .ret a
  | vis _ ih => exact .vis (ih e)

/-! ## Program points -/

theorem code_lt {off : Nat} {p : Atomic9.Instr × Nat} (h : scanCode off = some p) : off < 2 ^ 64 := by
  unfold scanCode at h
  split at h <;> first | decide | simp at h

theorem off_eq {base : Word} {off X : Nat} (h : base + BitVec.ofNat 64 off = base + BitVec.ofNat 64 X)
    (ho : off < 2 ^ 64) (hX : X < 2 ^ 64) : off = X := by
  have e := (BitVec.add_right_inj base).mp h
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hX] at this
  exact this

theorem step_at {base : Word} {s s' : State} {es : List Ev} {X len : Nat} {i : Atomic9.Instr}
    (h : Step base s es s') (hr : s.rip = base + BitVec.ofNat 64 X) (hc : scanCode X = some (i, len)) :
    ∃ m m', Atomic9.exec i s m len = .ok s' m' ∧ es = emits base s m X := by
  cases h with
  | @mk off len' i' _ _ m m' hr' hc' hx =>
    have e : off = X := off_eq (hr'.symm.trans hr) (code_lt hc') (code_lt hc)
    subst e
    rw [hc] at hc'
    cases hc'
    exact ⟨m, m', hx, rfl⟩

theorem no_step {base : Word} {s s' : State} {es : List Ev} {X : Nat}
    (h : Step base s es s') (hr : s.rip = base + BitVec.ofNat 64 X) (hX : X < 2 ^ 64)
    (hc : scanCode X = none) : False := by
  cases h with
  | @mk off _ _ _ _ _ _ hr' hc' _ =>
    have e : off = X := off_eq (hr'.symm.trans hr) (code_lt hc') hX
    subst e
    rw [hc] at hc'
    cases hc'

theorem rip_ne {base : Word} {s : State} {X Y : Nat} (hX : s.rip = base + BitVec.ofNat 64 X)
    (hY : s.rip = base + BitVec.ofNat 64 Y) (ne : X ≠ Y) (bX : X < 2 ^ 64) (bY : Y < 2 ^ 64) :
    False :=
  ne (off_eq (hX.symm.trans hY) bX bY)

/-! ## The invariant -/

/-- The scan's fixed registers: `r12` holds the arena to avoid, `ecx = 0`, `edx = 1`. -/
structure Regs (av : Addr) (s : State) : Prop where
  r12 : (s.read .r12).toNat = av
  ecx : Sz.d.read s .rcx = 0
  edx : Sz.d.read s .rdx = 1

theorem Regs.of {av : Addr} {s s' : State} (h : Regs av s) (h12 : s'.read .r12 = s.read .r12)
    (hc : s'.read .rcx = s.read .rcx) (hd : s'.read .rdx = s.read .rdx) : Regs av s' :=
  ⟨by rw [h12]; exact h.r12, by simp only [Sz.read, hc]; exact h.ecx,
    by simp only [Sz.read, hd]; exact h.edx⟩

theorem Regs.ofCorr {base : Word} {av : Addr} {st : St} {s : State} (h : Corr base av st s) :
    Regs av s := ⟨h.r12, h.ecx, h.edx⟩

theorem corr_rip {base : Word} {av : Addr} {st : St} {s : State} (x : Word)
    (hx : x = base + BitVec.ofNat 64 (pcAddr st.1)) (hrbx : (s.read .rbx).toNat = st.2)
    (hr : Regs av s) : Corr base av st { s with rip := x } :=
  ⟨hx, by rw [read_rip]; exact hrbx, by rw [read_rip]; exact hr.r12,
    by rw [dread_rip]; exact hr.ecx, by rw [dread_rip]; exact hr.edx⟩

/-- The machine is in the middle of a block, with residual IR tree `t`. -/
inductive Mid (base : Word) (av : Addr) : State → Tree (St ⊕ Exit) → Prop where
  | cx {s : State} {a : Addr} : s.rip = base + BitVec.ofNat 64 0xaa447 → Regs av s →
      (s.read .rbx).toNat = a → Sz.d.read s .rax = 0 → Mid base av s (block av (.head, a))
  | jt {s : State} {a : Addr} (x : BitVec 32) : s.rip = base + BitVec.ofNat 64 0xaa44b →
      Regs av s → (s.read .rbx).toNat = a → s.flags = subFlagsN (0#32) x →
      Mid base av s (cond (x == 0) (.ret (.inr (.acquired a))) (.ret (.inl (.step, a))))
  | cur {s : State} {n : Addr} : s.rip = base + BitVec.ofNat 64 0xaa572 → Regs av s →
      (s.read .rbx).toNat = n →
      Mid base av s (.vis .cursor fun (c : Addr) =>
        if n = c then .ret (.inl (.avoid, n)) else .ret (.inl (.head, n)))
  | jc {s : State} {n : Addr} (c : Word) : s.rip = base + BitVec.ofNat 64 0xaa579 → Regs av s →
      (s.read .rbx).toNat = n → s.flags = subFlagsN (s.read .rbx) c →
      Mid base av s (if n = c.toNat then .ret (.inl (.avoid, n)) else .ret (.inl (.head, n)))
  | ja {s : State} {a : Addr} : s.rip = base + BitVec.ofNat 64 0xaa582 → Regs av s →
      (s.read .rbx).toNat = a → s.flags = subFlagsN (s.read .r12) (s.read .rbx) →
      Mid base av s (block av (.avoid, a))
  | sk {s : State} {a : Addr} : s.rip = base + BitVec.ofNat 64 skipAddr → Regs av s →
      (s.read .rbx).toNat = a → s.read .r12 = s.read .rbx →
      Mid base av s (.vis (.next a) fun (n : Addr) => .ret (.inl (.wait, n)))
  | sj {s : State} {n : Addr} : s.rip = base + BitVec.ofNat 64 0xaa830 → Regs av s →
      (s.read .rbx).toNat = n → Mid base av s (.ret (.inl (.wait, n)))

/-- How a block ends: at the entry of the next IR state, or at `out:` after an acquired trylock. -/
def Done (base : Word) (av : Addr) : St ⊕ Exit → State → Prop
  | .inl st, s => Corr base av st s
  | .inr e, s => ∃ a, e = .acquired a ∧ s.rip = base + BitVec.ofNat 64 outAddr ∧
      (s.read .rbx).toNat = a

/-- The residual `t` advances by `es` to a middle point or a block end. -/
def Adv (base : Word) (av : Addr) (t : Tree (St ⊕ Exit)) (es : List Ev) (s' : State) : Prop :=
  ∃ t', Tree.Steps t es t' ∧ (Mid base av s' t' ∨ ∃ r, t' = .ret r ∧ Done base av r s')

/-! ## Inversion of each instruction -/

theorem inv_movAcc {s s' : State} {m m' : Memory} (ecx : Sz.d.read s .rcx = 0)
    (h : Atomic9.exec movAcc s m 2 = .ok s' m') : s' = afterMov s := by
  rw [exec_movAcc, ecx] at h
  cases h
  rfl

theorem inv_cmpxchg {s s' : State} {m m' : Memory} (eax : Sz.d.read s .rax = 0)
    (h : Atomic9.exec cmpxchgLock s m 4 = .ok s' m') :
    ∃ w, loadN m (s.read .rbx) 4 = some w ∧ s'.rip = s.rip + 4#64 ∧
      s'.flags = subFlagsN (0#32) (w.setWidth 32) ∧ ∀ r, r ≠ .rax → s'.read r = s.read r := by
  cases hw : loadN m (s.read .rbx) 4 with
  | none => rw [exec_cmpxchgLock_none s m hw] at h; cases h
  | some w =>
    refine ⟨w, rfl, ?_⟩
    by_cases he : Sz.d.read s .rax = w.setWidth Sz.d.bits
    · rw [exec_cmpxchgLock_eq s m w hw he] at h
      split at h
      · cases h
        refine ⟨rfl, ?_, fun r _ => rfl⟩
        show subFlagsN (Sz.d.read s .rax) _ = _
        rw [eax]
        rfl
      · cases h
    · rw [exec_cmpxchgLock_ne s m w hw he] at h
      split at h
      · cases h
        refine ⟨rfl, ?_, fun r hr => read_eax_other s _ r hr⟩
        show subFlagsN (Sz.d.read s .rax) _ = _
        rw [eax]
        rfl
      · cases h

theorem inv_jcc {c : Cond} {rel : BitVec 32} {s s' : State} {m m' : Memory} {len : Nat} {v : Bool}
    (hv : c.eval s.flags = some v) (h : Ext.exec (.jcc c rel) s m len = .ok s' m') :
    s' = { s with rip := if v then s.rip + BitVec.ofNat 64 len + rel.signExtend 64
      else s.rip + BitVec.ofNat 64 len } := by
  rw [exec_jcc c rel s m len v hv] at h
  cases h
  rfl

theorem inv_loadNext {s s' : State} {m m' : Memory}
    (h : Atomic9.exec loadNext s m 7 = .ok s' m') :
    ∃ n, loadN m (s.read .rbx + 0x870#64) 8 = some n ∧
      s' = { (s.write .rbx n) with rip := s.rip + 7#64 } := by
  cases hn : loadN m (s.read .rbx + 0x870#64) 8 with
  | none => rw [exec_loadNext_none s m hn] at h; cases h
  | some n =>
    rw [exec_loadNext s m n hn] at h
    cases h
    exact ⟨n, rfl, rfl⟩

theorem inv_cmpCursor {base : Word} {s s' : State} {m m' : Memory}
    (rip : s.rip = base + BitVec.ofNat 64 (stepAddr + 7))
    (h : Atomic9.exec cmpCursor s m 7 = .ok s' m') :
    ∃ c, loadN m (base + BitVec.ofNat 64 cursorAddr) 8 = some c ∧
      s' = { s with flags := subFlagsN (s.read .rbx) c, rip := s.rip + 7#64 } := by
  cases hc : loadN m (base + BitVec.ofNat 64 cursorAddr) 8 with
  | none => rw [exec_cmpCursor_none base s m rip hc] at h; cases h
  | some c =>
    rw [exec_cmpCursor base s m c rip hc] at h
    cases h
    exact ⟨c, rfl, rfl⟩

theorem inv_loadAvoidNext {s s' : State} {m m' : Memory}
    (h : Atomic9.exec loadAvoidNext s m 8 = .ok s' m') :
    ∃ n, loadN m (s.read .r12 + 0x870#64) 8 = some n ∧
      s' = { (s.write .rbx n) with rip := s.rip + 8#64 } := by
  cases hn : loadN m (s.read .r12 + 0x870#64) 8 with
  | none => rw [exec_loadAvoidNext_none s m hn] at h; cases h
  | some n =>
    rw [exec_loadAvoidNext s m n hn] at h
    cases h
    exact ⟨n, rfl, rfl⟩

theorem read_write_rip (s : State) (n x : Word) (r : Reg) (h : r ≠ .rbx) :
    ({ (s.write .rbx n) with rip := x } : State).read r = s.read r := by
  rw [read_rip]; exact State.read_write_other s .rbx r n h

/-! ## What each access instruction emits -/

theorem emits_cx (base : Word) (s : State) (m : Memory) (w : Word)
    (hw : loadN m (s.read .rbx) 4 = some w) :
    emits base s m 0xaa447 = [(⟨.trylock (s.read .rbx).toNat, (w.setWidth 32 == 0 : Bool)⟩ : Ev)] := by
  unfold emits
  rw [ite_eq_left rfl, hw]

theorem emits_next (base : Word) (s : State) (m : Memory) (n : Word)
    (hn : loadN m (s.read .rbx + 0x870#64) 8 = some n) :
    emits base s m 0xaa56b = [(⟨.next (s.read .rbx).toNat, n.toNat⟩ : Ev)] := by
  unfold emits
  rw [ite_eq_right (by decide), ite_eq_left rfl, hn]

theorem emits_cursor (base : Word) (s : State) (m : Memory) (c : Word)
    (hc : loadN m (base + BitVec.ofNat 64 cursorAddr) 8 = some c) :
    emits base s m 0xaa572 = [(⟨.cursor, c.toNat⟩ : Ev)] := by
  unfold emits
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hc]

theorem emits_skip (base : Word) (s : State) (m : Memory) (n : Word)
    (hn : loadN m (s.read .r12 + 0x870#64) 8 = some n) :
    emits base s m 0xaa828 = [(⟨.next (s.read .r12).toNat, n.toNat⟩ : Ev)] := by
  unfold emits
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hn]

theorem emits_none (base : Word) (s : State) (m : Memory) (off : Nat)
    (h : off ≠ 0xaa447 ∧ off ≠ 0xaa56b ∧ off ≠ 0xaa572 ∧ off ≠ 0xaa828) :
    emits base s m off = [] := by
  unfold emits
  rw [ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2.1, ite_eq_right h.2.2.2]

/-! ## One step from each point -/

theorem adv_head {base : Word} {av a : Addr} {s s' : State} {es : List Ev}
    (hc : Corr base av (.head, a) s) (h : Step base s es s') : Adv base av (block av (.head, a)) es s' := by
  have rip : s.rip = base + BitVec.ofNat 64 0xaa445 := hc.rip
  obtain ⟨m, m', hx, rfl⟩ := step_at h rip (X := 0xaa445) rfl
  have e := inv_movAcc hc.ecx hx
  subst e
  refine ⟨_, .refl _, .inl (.cx ?_ ?_ ?_ (afterMov_eax s))⟩
  · show s.rip + 2#64 = _
    rw [rip]; exact rip2 base _ _ _ (by decide)
  · exact (Regs.ofCorr hc).of (afterMov_read s _ (by decide)) (afterMov_read s _ (by decide))
      (afterMov_read s _ (by decide))
  · rw [afterMov_read s _ (by decide)]; exact hc.rbx

theorem adv_cx {base : Word} {av a : Addr} {s s' : State} {es : List Ev}
    (rip : s.rip = base + BitVec.ofNat 64 0xaa447) (hr : Regs av s) (rbx : (s.read .rbx).toNat = a)
    (eax : Sz.d.read s .rax = 0) (h : Step base s es s') :
    Adv base av (block av (.head, a)) es s' := by
  obtain ⟨m, m', hx, hes⟩ := step_at h rip (X := 0xaa447) rfl
  rw [hes]
  obtain ⟨w, hw, r', fl, rd⟩ := inv_cmpxchg eax hx
  rw [emits_cx base s m w hw, rbx]
  refine ⟨_, .vis (.refl _), .inl (.jt (w.setWidth 32) ?_ ?_ ?_ fl)⟩
  · rw [r', rip]; exact rip2 base _ _ _ (by decide)
  · exact hr.of (rd _ (by decide)) (rd _ (by decide)) (rd _ (by decide))
  · rw [rd _ (by decide)]; exact rbx

theorem adv_jt {base : Word} {av a : Addr} {s s' : State} {es : List Ev} (x : BitVec 32)
    (rip : s.rip = base + BitVec.ofNat 64 0xaa44b) (hr : Regs av s) (rbx : (s.read .rbx).toNat = a)
    (fl : s.flags = subFlagsN (0#32) x) (h : Step base s es s') :
    Adv base av (cond (x == 0) (.ret (.inr (.acquired a))) (.ret (.inl (.step, a)))) es s' := by
  obtain ⟨m, m', hx, hes⟩ := step_at h rip (X := 0xaa44b) rfl
  rw [hes]
  rw [head_jne base s m x rip fl] at hx
  cases hx
  refine ⟨_, .refl _, .inr ?_⟩
  by_cases e : x = 0
  · have b : (x == 0) = true := by rw [beq_iff_eq]; exact e
    rw [b]
    refine ⟨.inr (.acquired a), rfl, a, rfl, ?_, rbx⟩
    show base + BitVec.ofNat 64 (if x = 0 then outAddr else stepAddr) = _
    rw [ite_eq_left e]
  · have b : (x == 0) = false := by rw [beq_eq_false_iff_ne]; exact e
    rw [b]
    refine ⟨.inl (.step, a), rfl, ⟨?_, rbx, hr.r12, hr.ecx, hr.edx⟩⟩
    show base + BitVec.ofNat 64 (if x = 0 then outAddr else stepAddr) = _
    rw [ite_eq_right e]
    rfl

theorem adv_step {base : Word} {av a : Addr} {s s' : State} {es : List Ev}
    (hc : Corr base av (.step, a) s) (h : Step base s es s') :
    Adv base av (block av (.step, a)) es s' := by
  have rip : s.rip = base + BitVec.ofNat 64 0xaa56b := hc.rip
  obtain ⟨m, m', hx, hes⟩ := step_at h rip (X := 0xaa56b) rfl
  rw [hes]
  obtain ⟨n, hn, e⟩ := inv_loadNext hx
  subst e
  rw [emits_next base s m n hn, hc.rbx]
  refine ⟨_, .vis (.refl _), .inl (.cur ?_ ?_ ?_)⟩
  · show s.rip + 7#64 = _
    rw [rip]; exact rip2 base _ _ _ (by decide)
  · exact (Regs.ofCorr hc).of (read_write_rip s n _ _ (by decide))
      (read_write_rip s n _ _ (by decide)) (read_write_rip s n _ _ (by decide))
  · rw [read_rip, State.read_write_same]

theorem adv_cur {base : Word} {av n : Addr} {s s' : State} {es : List Ev}
    (rip : s.rip = base + BitVec.ofNat 64 0xaa572) (hr : Regs av s) (rbx : (s.read .rbx).toNat = n)
    (h : Step base s es s') :
    Adv base av (.vis .cursor fun (c : Addr) =>
      if n = c then .ret (.inl (.avoid, n)) else .ret (.inl (.head, n))) es s' := by
  obtain ⟨m, m', hx, hes⟩ := step_at h rip (X := 0xaa572) rfl
  rw [hes]
  obtain ⟨c, hcur, e⟩ := inv_cmpCursor rip hx
  subst e
  rw [emits_cursor base s m c hcur]
  refine ⟨_, .vis (.refl _), .inl (.jc c ?_ (hr.of rfl rfl rfl) rbx rfl)⟩
  show s.rip + 7#64 = _
  rw [rip]; exact rip2 base _ _ _ (by decide)

theorem adv_jc {base : Word} {av n : Addr} {s s' : State} {es : List Ev} (c : Word)
    (rip : s.rip = base + BitVec.ofNat 64 0xaa579) (hr : Regs av s) (rbx : (s.read .rbx).toNat = n)
    (fl : s.flags = subFlagsN (s.read .rbx) c) (h : Step base s es s') :
    Adv base av (if n = c.toNat then .ret (.inl (.avoid, n)) else .ret (.inl (.head, n))) es s' := by
  obtain ⟨m, m', hx, hes⟩ := step_at h rip (X := 0xaa579) rfl
  rw [hes]
  rw [exec_jneHead base s m (s.read .rbx) c rip fl] at hx
  cases hx
  refine ⟨_, .refl _, .inr ?_⟩
  by_cases e : s.read .rbx = c
  · have e' : n = c.toNat := by rw [← rbx, e]
    rw [ite_eq_left e']
    refine ⟨.inl (.avoid, n), rfl, ⟨?_, rbx, hr.r12, hr.ecx, hr.edx⟩⟩
    show base + BitVec.ofNat 64 (if s.read .rbx = c then avoidAddr else headAddr) = _
    rw [ite_eq_left e]
    rfl
  · have e' : ¬ n = c.toNat := fun h => e (BitVec.eq_of_toNat_eq (by rw [rbx]; exact h))
    rw [ite_eq_right e']
    refine ⟨.inl (.head, n), rfl, ⟨?_, rbx, hr.r12, hr.ecx, hr.edx⟩⟩
    show base + BitVec.ofNat 64 (if s.read .rbx = c then avoidAddr else headAddr) = _
    rw [ite_eq_right e]
    rfl

theorem adv_avoid {base : Word} {av a : Addr} {s s' : State} {es : List Ev}
    (hc : Corr base av (.avoid, a) s) (h : Step base s es s') :
    Adv base av (block av (.avoid, a)) es s' := by
  have rip : s.rip = base + BitVec.ofNat 64 0xaa57f := hc.rip
  have hr := Regs.ofCorr hc
  have rbx := hc.rbx
  obtain ⟨m, m', hx, hes⟩ := step_at h rip (X := 0xaa57f) rfl
  rw [hes]
  rw [exec_cmpAvoid] at hx
  cases hx
  refine ⟨_, .refl _, .inl (.ja ?_ (hr.of rfl rfl rfl) rbx rfl)⟩
  show s.rip + 3#64 = _
  rw [rip]; exact rip2 base _ _ _ (by decide)

theorem adv_ja {base : Word} {av a : Addr} {s s' : State} {es : List Ev}
    (rip : s.rip = base + BitVec.ofNat 64 0xaa582) (hr : Regs av s) (rbx : (s.read .rbx).toNat = a)
    (fl : s.flags = subFlagsN (s.read .r12) (s.read .rbx)) (h : Step base s es s') :
    Adv base av (block av (.avoid, a)) es s' := by
  obtain ⟨m, m', hx, hes⟩ := step_at h rip (X := 0xaa582) rfl
  rw [hes]
  have hv := eval_e (s.read .r12) (s.read .rbx)
  rw [← fl] at hv
  have e := inv_jcc hv (by rw [← exec_base]; exact hx)
  rw [e]
  by_cases q : s.read .r12 = s.read .rbx
  · have q' : a = av := by rw [← rbx, ← hr.r12, q]
    have tb : block av (.avoid, a) = .vis (.next a) fun (n : Addr) => .ret (.inl (.wait, n)) := by
      show (if a = av then _ else _) = _
      rw [ite_eq_left q']
    rw [tb]
    refine ⟨_, .refl _, .inl (.sk ?_ (hr.of rfl rfl rfl) rbx q)⟩
    show (if decide (s.read .r12 = s.read .rbx) = true then _ else _) = _
    simp only [decide_eq_true q, ite_true]
    rw [rip]
    exact rip3 base _ _ _ _ (by decide)
  · have q' : ¬ a = av := fun e => q (BitVec.eq_of_toNat_eq (by rw [hr.r12, rbx, e]))
    have tb : block av (.avoid, a) = .ret (.inl (.wait, a)) := by
      show (if a = av then _ else _) = _
      rw [ite_eq_right q']
    rw [tb]
    refine ⟨_, .refl _, .inr ⟨.inl (.wait, a), rfl, ⟨?_, rbx, hr.r12, hr.ecx, hr.edx⟩⟩⟩
    show (if decide (s.read .r12 = s.read .rbx) = true then _ else _) = _
    simp only [decide_eq_false q, Bool.false_eq_true, ite_false]
    rw [rip]
    exact rip2 base _ _ _ (by decide)

theorem adv_sk {base : Word} {av a : Addr} {s s' : State} {es : List Ev}
    (rip : s.rip = base + BitVec.ofNat 64 skipAddr) (hr : Regs av s) (rbx : (s.read .rbx).toNat = a)
    (q : s.read .r12 = s.read .rbx) (h : Step base s es s') :
    Adv base av (.vis (.next a) fun (n : Addr) => .ret (.inl (.wait, n))) es s' := by
  obtain ⟨m, m', hx, hes⟩ := step_at h rip (X := 0xaa828) rfl
  rw [hes]
  obtain ⟨n, hn, e⟩ := inv_loadAvoidNext hx
  subst e
  rw [emits_skip base s m n hn, q, rbx]
  refine ⟨_, .vis (.refl _), .inl (.sj ?_ ?_ ?_)⟩
  · show s.rip + 8#64 = _
    rw [rip]; exact rip2 base _ _ _ (by decide)
  · exact hr.of (read_write_rip s n _ _ (by decide))
      (read_write_rip s n _ _ (by decide)) (read_write_rip s n _ _ (by decide))
  · rw [read_rip, State.read_write_same]

theorem adv_sj {base : Word} {av n : Addr} {s s' : State} {es : List Ev}
    (rip : s.rip = base + BitVec.ofNat 64 0xaa830) (hr : Regs av s) (rbx : (s.read .rbx).toNat = n)
    (h : Step base s es s') :
    Adv base av (.ret (.inl (.wait, n))) es s' := by
  obtain ⟨m, m', hx, hes⟩ := step_at h rip (X := 0xaa830) rfl
  rw [hes, emits_none base s m _ (by decide)]
  rw [exec_jmpWait] at hx
  cases hx
  refine ⟨.ret (.inl (.wait, n)), .refl _, .inr ⟨.inl (.wait, n), rfl, ?_⟩⟩
  show Corr base av (.wait, n) _
  refine corr_rip _ ?_ rbx hr
  show _ = base + BitVec.ofNat 64 waitAddr
  rw [rip]; exact rip3 base _ _ _ _ (by decide)

theorem adv_mid {base : Word} {av : Addr} {s s' : State} {t : Tree (St ⊕ Exit)} {es : List Ev}
    (hm : Mid base av s t) (h : Step base s es s') : Adv base av t es s' := by
  cases hm with
  | cx rip hr rbx eax => exact adv_cx rip hr rbx eax h
  | jt x rip hr rbx fl => exact adv_jt x rip hr rbx fl h
  | cur rip hr rbx => exact adv_cur rip hr rbx h
  | jc c rip hr rbx fl => exact adv_jc c rip hr rbx fl h
  | ja rip hr rbx fl => exact adv_ja rip hr rbx fl h
  | sk rip hr rbx q => exact adv_sk rip hr rbx q h
  | sj rip hr rbx => exact adv_sj rip hr rbx h

/-! ## Chains -/

/-- Where a chain from `(st₀, s₀)` can be: at a block entry, in a block, or at `out:`. -/
def Inv (base : Word) (av : Addr) (st₀ : St) (es : List Ev) (s : State) : Prop :=
  (∃ k st, Reach av k st₀ es st ∧ Corr base av st s) ∨
  (∃ k st es₁ es₂ t, Reach av k st₀ es₁ st ∧ es = es₁ ++ es₂ ∧ Tree.Steps (block av st) es₂ t ∧
    Mid base av s t) ∨
  (∃ a, Runs av st₀ es (.acquired a) ∧ s.rip = base + BitVec.ofNat 64 outAddr ∧
    (s.read .rbx).toNat = a)

theorem inv_close {base : Word} {av : Addr} {st₀ st : St} {k : Nat} {es₁ es₂ : List Ev}
    {s' : State} (hr : Reach av k st₀ es₁ st) (hadv : Adv base av (block av st) es₂ s') :
    Inv base av st₀ (es₁ ++ es₂) s' := by
  obtain ⟨t', ht, hm | ⟨r, rfl, hd⟩⟩ := hadv
  · exact .inr (.inl ⟨k, st, es₁, es₂, t', hr, rfl, ht, hm⟩)
  · have hrun := ht.runs
    cases r with
    | inl st' => exact .inl ⟨k + 1, st', .tail hr hrun, hd⟩
    | inr e =>
      obtain ⟨a, rfl, rip, rbx⟩ := hd
      exact .inr (.inr ⟨a, ⟨k, st, es₁, es₂, hr, hrun, rfl⟩, rip, rbx⟩)

theorem adv_entry {base : Word} {av : Addr} {st : St} {s s' : State} {es : List Ev}
    (hc : Corr base av st s) (h : Step base s es s') : Adv base av (block av st) es s' := by
  obtain ⟨p, a⟩ := st
  cases p with
  | head => exact adv_head hc h
  | step => exact adv_step hc h
  | avoid => exact adv_avoid hc h
  | wait =>
    have rip : s.rip = base + BitVec.ofNat 64 0xaa588 := hc.rip
    exact (no_step h rip (by decide) rfl).elim

theorem inv_step {base : Word} {av : Addr} {st₀ : St} {es es' : List Ev} {s s' : State}
    (hi : Inv base av st₀ es s) (h : Step base s es' s') : Inv base av st₀ (es ++ es') s' := by
  rcases hi with ⟨k, st, hr, hc⟩ | ⟨k, st, es₁, es₂, t, hr, rfl, ht, hm⟩ | ⟨a, _, rip, _⟩
  · exact inv_close hr (adv_entry hc h)
  · obtain ⟨t', ht', rest⟩ := adv_mid hm h
    rw [List.append_assoc]
    exact inv_close hr ⟨t', ht.trans ht', rest⟩
  · exact (no_step h rip (by decide) rfl).elim

theorem inv_steps {base : Word} {av : Addr} {st₀ : St} {s₀ s : State} {es : List Ev}
    (h₀ : Corr base av st₀ s₀) (h : Steps base s₀ es s) : Inv base av st₀ es s := by
  induction h with
  | refl => exact .inl ⟨0, st₀, .refl _, h₀⟩
  | tail _ hs ih => exact inv_step ih hs

/-! ## Conclusions -/

theorem pcAddr_lt (p : Pc) : pcAddr p < 2 ^ 64 := by cases p <;> decide

theorem pcAddr_ne_out (p : Pc) : pcAddr p ≠ outAddr := by cases p <;> decide

theorem pcAddr_inj {p q : Pc} (h : pcAddr p = pcAddr q) : p = q := by
  cases p <;> cases q <;> first | rfl | (exact absurd h (by decide))

theorem mid_rip {base : Word} {av : Addr} {s : State} {t : Tree (St ⊕ Exit)}
    (hm : Mid base av s t) : ∃ X, s.rip = base + BitVec.ofNat 64 X ∧
      X ∈ [0xaa447, 0xaa44b, 0xaa572, 0xaa579, 0xaa582, 0xaa828, 0xaa830] := by
  cases hm with
  | cx rip => exact ⟨_, rip, by decide⟩
  | jt _ rip => exact ⟨_, rip, by decide⟩
  | cur rip => exact ⟨_, rip, by decide⟩
  | jc _ rip => exact ⟨_, rip, by decide⟩
  | ja rip => exact ⟨_, rip, by decide⟩
  | sk rip => exact ⟨_, rip, by decide⟩
  | sj rip => exact ⟨_, rip, by decide⟩

theorem mid_not_at {base : Word} {av : Addr} {s : State} {t : Tree (St ⊕ Exit)} {Y : Nat}
    (hm : Mid base av s t) (hY : s.rip = base + BitVec.ofNat 64 Y)
    (out : Y ∈ [0xaa445, 0xaa56b, 0xaa57f, 0xaa588, 0xaa451]) : False := by
  obtain ⟨X, hX, mem⟩ := mid_rip hm
  have e := off_eq (hX.symm.trans hY) (by simp at mem; omega) (by simp at out; omega)
  subst e
  simp at mem out
  omega

theorem steps_reach {base : Word} {av : Addr} {st₀ : St} {s₀ s : State} {es : List Ev} {p : Pc}
    (h₀ : Corr base av st₀ s₀) (h : Steps base s₀ es s)
    (at_ : s.rip = base + BitVec.ofNat 64 (pcAddr p)) :
    ∃ k a, Reach av k st₀ es (p, a) ∧ Corr base av (p, a) s := by
  rcases inv_steps h₀ h with ⟨k, ⟨q, a⟩, hr, hc⟩ | ⟨_, _, _, _, _, _, _, _, hm⟩ | ⟨_, _, rip, _⟩
  · have e : q = p := pcAddr_inj (off_eq (hc.rip.symm.trans at_) (pcAddr_lt _) (pcAddr_lt _))
    subst e
    exact ⟨k, a, hr, hc⟩
  · exact (mid_not_at hm at_ (by cases p <;> decide)).elim
  · exact (rip_ne rip at_ (by cases p <;> decide) (by decide) (pcAddr_lt p)).elim

theorem steps_out {base : Word} {av : Addr} {st₀ : St} {s₀ s : State} {es : List Ev}
    (h₀ : Corr base av st₀ s₀) (h : Steps base s₀ es s)
    (out : s.rip = base + BitVec.ofNat 64 outAddr) :
    ∃ a, Runs av st₀ es (.acquired a) ∧ (s.read .rbx).toNat = a := by
  rcases inv_steps h₀ h with ⟨k, ⟨q, a⟩, hr, hc⟩ | ⟨_, _, _, _, _, _, _, _, hm⟩ | ⟨a, hrun, _, rbx⟩
  · exact (rip_ne hc.rip out (pcAddr_ne_out q) (pcAddr_lt q) (by decide)).elim
  · exact (mid_not_at hm out (by decide)).elim
  · exact ⟨a, hrun, rbx⟩

/-- Every IR tree has a complete run (answer each request arbitrarily). -/
theorem tree_runs {α : Type} : ∀ t : Tree α, ∃ es a, t.Runs es a
  | .ret a => ⟨[], a, .ret a⟩
  | .vis r k => by
    have x : r.Ans := by
      cases r
      · exact (0 : Addr)
      · exact false
      · exact (0 : Addr)
      · exact ()
    obtain ⟨es, a, h⟩ := tree_runs (k x)
    exact ⟨_, a, .vis h⟩

theorem steps_complete {α : Type} {t t' : Tree α} {es : List Ev} (h : Tree.Steps t es t') :
    ∃ es' a, t.Runs (es ++ es') a := by
  induction h with
  | refl t => obtain ⟨es', a, h⟩ := tree_runs t; exact ⟨es', a, h⟩
  | vis _ ih => obtain ⟨es', a, h⟩ := ih; exact ⟨es', a, .vis h⟩

theorem steps_prefix {base : Word} {av : Addr} {st₀ : St} {s₀ s : State} {es : List Ev}
    (h₀ : Corr base av st₀ s₀) (h : Steps base s₀ es s) :
    ∃ k st es₁ es₂, Reach av k st₀ es₁ st ∧ es = es₁ ++ es₂ ∧
      ∃ es₃ r, (block av st).Runs (es₂ ++ es₃) r := by
  rcases inv_steps h₀ h with ⟨k, st, hr, _⟩ | ⟨k, st, es₁, es₂, t, hr, rfl, ht, _⟩ |
      ⟨a, ⟨k, st, es₁, es₂, hr, hrun, rfl⟩, _⟩
  · obtain ⟨es₃, r, hb⟩ := tree_runs (block av st)
    exact ⟨k, st, es, [], hr, by simp, es₃, r, by simpa using hb⟩
  · exact ⟨k, st, es₁, es₂, hr, rfl, steps_complete ht⟩
  · exact ⟨k, st, es₁, es₂, hr, rfl, [], _, by simpa using hrun⟩

theorem steps_waited {base : Word} {av : Addr} {st₀ : St} {s₀ s s' : State} {es : List Ev}
    {Lock : State → State → Prop} (contract : LockContract base Lock)
    (h₀ : Corr base av st₀ s₀) (h : Steps base s₀ es s)
    (at_ : s.rip = base + BitVec.ofNat 64 waitAddr) (hl : Lock s s') :
    ∃ a, Runs av st₀ (es ++ [⟨.lock a, ()⟩]) (.waited a) ∧
      s'.rip = base + BitVec.ofNat 64 outAddr ∧ (s'.read .rbx).toNat = a := by
  obtain ⟨k, a, hr, hc⟩ := steps_reach (p := .wait) h₀ h at_
  obtain ⟨rip', rbx'⟩ := contract s s' at_ hl
  exact ⟨a, ⟨k, (.wait, a), es, _, hr, .vis (.ret _), rfl⟩, rip', by rw [rbx']; exact hc.rbx⟩

end Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned
