module

public import Silmaril.Proofs.SSA.CASTimestampCollapse.Bounds
import Silmaril.SSA.Krishnaswami9BA.RA.Erase.Thms

/-! Preservation of the bounds by Neel Krishnaswami's atomic pool. -/

public section
namespace SSA.CASTimestampCollapse.Proofs

open Nom RAV CASViewRefinement
variable {A X : Type} [DecidableEq A] {v : Views A} {m n : Mem A} {V W : RA.View A}
  {l : A} {t : ℕ}

private theorem put (b : Bounded v m l t) (i : Thr A) (h : V.ts l ≤ t) :
    Bounded (v.setView i V) m l t := by
  refine ⟨fun j => ?_, fun a => ?_, b.message⟩
  · by_cases eq : j = i
    · subst j; rw [Views.view_setView_self]; exact h
    · rw [Views.view_setView_of_ne _ eq]; exact b.thread _
  · rw [Views.lock_setView]; exact b.lock _

private theorem store (b : Bounded v m l t) (a : A) (h : V.ts l ≤ t) :
    Bounded (v.setLock a V) m l t := by
  refine ⟨fun j => ?_, fun k => ?_, b.message⟩
  · rw [Views.view_setLock]; exact b.thread _
  · by_cases eq : k = a
    · subst k; rw [Views.lock_setLock_self]; exact h
    · rw [Views.lock_setLock_of_ne _ eq]; exact b.lock _

private theorem drop (b : Bounded v m l t) (a : A) : Bounded (v.dropThr a) m l t := by
  refine ⟨fun j => ?_, b.lock, b.message⟩
  by_cases eq : j = .inl a
  · subst j; rw [Views.view_dropThr_self]; exact Nat.zero_le _
  · rw [Views.view_dropThr_of_ne _ eq]; exact b.thread _

private theorem take (b : Bounded v m l t) (a : A) : Bounded (v.dropLock a) m l t := by
  refine ⟨fun j => ?_, fun k => ?_, b.message⟩
  · rw [Views.view_dropLock]; exact b.thread _
  · by_cases eq : k = a
    · subst k; rw [Views.lock_dropLock_self]; exact Nat.zero_le _
    · rw [Views.lock_dropLock_of_ne _ eq]; exact b.lock _

variable [Infinite A] [Nominal A X] {c d : Config A X} {B : Finset A}

private theorem ordinary (p : Pending v m V) (fr : Disjoint B (supp v))
    (k : (Std.asigD16 A).Kind) (a : (Std.asigD16 A).Arg k) {b : (Std.asigD16 A).Ret k}
    (hs : (mach A).ActStep ⟨k, (a, V)⟩ m B (b, W) n) : Pending v n W := by
  obtain ⟨_, step, mem, sub, _⟩ := hs
  have ok := step.trans_ne (Option.some_ne_none _)
  cases k with
  | read =>
    obtain ⟨h, e, _⟩ := RAV.read_ne_none ok
    obtain ⟨_, _, _, rfl, rfl⟩ := RAV.read_mem e step mem sub
    exact acquire p e h.msg_lastTs
  | write =>
    obtain ⟨l, x⟩ := a
    obtain ⟨h, e, _⟩ := RAV.write_ne_none ok
    obtain ⟨_, _, _, ht, _, later, rfl, rfl⟩ := RAV.write_mem e step mem sub
    exact overwrite p e ht later
  | alloc =>
    obtain ⟨rfl, fm, _, _, _, ht, rfl, rfl⟩ := RAV.alloc_mem step mem sub
    exact allocate p (Finset.disjoint_singleton_left.mp fr) fm ht
  | free =>
    obtain ⟨h, e, _⟩ := RAV.free_ne_none ok
    obtain ⟨_, _, rfl, rfl⟩ := RAV.free_mem e step mem sub
    exact remove p _
  | flip =>
    obtain ⟨_, rfl, rfl⟩ := RAV.flip_mem step mem sub
    exact p

private theorem action (p : Pending v m V) (hc : Atomic.Chain m) (fr : Disjoint B (supp v))
    (k : (Atomic.asig A).Kind) (a : (Atomic.asig A).Arg k) {b : (Atomic.asig A).Ret k}
    (hs : (Atomic.mach A).ActStep ⟨k, (a, V)⟩ m B (b, W) n) : Pending v n W := by
  cases k with
  | inl k => exact ordinary p fr k a hs
  | inr k =>
    cases k with
    | allocAt => exact ordinary p fr .alloc a hs
    | cas =>
      obtain ⟨l, x, y⟩ := a
      obtain ⟨_, step, mem, sub, _⟩ := hs
      obtain ⟨h, e, _⟩ := Atomic.cas_ne_none (step.trans_ne (Option.some_ne_none _))
      rcases Atomic.cas_mem_chain (hc _ _ e) e step mem sub with
        ⟨_, _, hr, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
      · exact acquire p e hr.1
      · exact append p e
    | xchg =>
      obtain ⟨l, y⟩ := a
      obtain ⟨_, step, mem, sub, _⟩ := hs
      obtain ⟨h, e, _⟩ := Atomic.xchg_ne_none (step.trans_ne (Option.some_ne_none _))
      obtain ⟨_, rfl, rfl⟩ := Atomic.xchg_mem_chain (hc _ _ e) e step mem sub
      exact append p e
    | unshare =>
      obtain ⟨_, step, mem, sub, _⟩ := hs
      obtain ⟨h, e, _⟩ := Atomic.unshare_ne_none (step.trans_ne (Option.some_ne_none _))
      obtain ⟨_, _, ht, _, later, rfl, rfl⟩ := Atomic.unshare_mem_chain (hc _ _ e) e step mem sub
      exact overwrite (acquire p e h.msg_lastTs) e ht later

/-- Clock bounds and consecutiveness survive every physical scheduler step. -/
theorem clocked_step (h : Clocked c.2 m) (st : RPoolStep (Atomic.mach A) c m B d n) :
    Clocked d.2 n := by
  cases st with
  | @base σ v i k a _ _ _ _ b W _ hs _ fr =>
    have p : Pending v m (v.view i) := fun l j e => ⟨h.bound l j e, (h.bound l j e).thread i⟩
    have q := action p h.chain fr k a hs
    exact ⟨h.chain.step k a _ _ b W _ hs, fun l j e => put (q l j e).1 i (q l j e).2⟩
  | detach => exact h
  | @fork _ _ i _ _ a =>
    exact ⟨h.chain, fun l j e => put (h.bound l j e) (.inl a) ((h.bound l j e).thread i)⟩
  | @join _ _ i a =>
    refine ⟨h.chain, fun l j e => ?_⟩
    have b := h.bound l j e
    exact drop (put b i (max_le (b.thread i) (b.thread (.inl a)))) a
  | newlock | release =>
    exact ⟨h.chain, fun l j e => store (h.bound l j e) _ ((h.bound l j e).thread _)⟩
  | @acquire _ _ i a | @destroy _ _ i a =>
    refine ⟨h.chain, fun l j e => ?_⟩
    have b := h.bound l j e
    exact take (put b i (max_le (b.thread i) (b.lock a))) a

/-- This invariant needs neither safety nor an ownership assumption. -/
theorem clocked_reaches (h : Clocked c.2 m) (hr : RPoolReaches (Atomic.mach A) c m d n) :
    Clocked d.2 n := by
  induction hr with
  | refl => exact h
  | step st _ ih => exact ih (clocked_step h st)

end SSA.CASTimestampCollapse.Proofs
