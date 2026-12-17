module

public import Silmaril.Proofs.SSA.CASContinuation.Guards

public section
namespace SSA.CASContinuation

open Nom RAV
variable {A : Type} {G : Finset A} {v w : Views A} {V W : RA.View A}

theorem ViewsEq.symm (p : ViewsEq G v w) : ViewsEq G w v :=
  ⟨fun i => (p.1 i).symm, fun a => (p.2 a).symm⟩

theorem ViewsEq.init (p : ViewEq G V W) : ViewsEq G (Views.init V) (Views.init W) :=
  ⟨fun i => by cases i <;> first | exact p | exact ViewEq.refl _, fun _ => ViewEq.refl _⟩

variable [DecidableEq A]

theorem ViewsEq.put (p : ViewsEq G v w) (i : Thr A) (q : ViewEq G V W) :
    ViewsEq G (v.setView i V) (w.setView i W) := by
  constructor
  · intro j
    by_cases h : j = i
    · subst j; rw [Views.view_setView_self, Views.view_setView_self]; exact q
    · rw [Views.view_setView_of_ne _ h, Views.view_setView_of_ne _ h]; exact p.1 _
  · intro a
    rw [Views.lock_setView, Views.lock_setView]
    exact p.2 a

theorem ViewsEq.drop (p : ViewsEq G v w) (a : A) :
    ViewsEq G (v.dropThr a) (w.dropThr a) := by
  refine ⟨fun i => ?_, p.2⟩
  by_cases h : i = .inl a
  · subst i; rw [Views.view_dropThr_self, Views.view_dropThr_self]; exact ViewEq.refl _
  · rw [Views.view_dropThr_of_ne _ h, Views.view_dropThr_of_ne _ h]; exact p.1 _

theorem ViewsEq.store (p : ViewsEq G v w) (a : A) (q : ViewEq G V W) :
    ViewsEq G (v.setLock a V) (w.setLock a W) := by
  refine ⟨fun i => ?_, fun l => ?_⟩
  · rw [Views.view_setLock, Views.view_setLock]; exact p.1 _
  · by_cases h : l = a
    · subst l; rw [Views.lock_setLock_self, Views.lock_setLock_self]; exact q
    · rw [Views.lock_setLock_of_ne _ h, Views.lock_setLock_of_ne _ h]; exact p.2 _

theorem ViewsEq.take (p : ViewsEq G v w) (a : A) :
    ViewsEq G (v.dropLock a) (w.dropLock a) := by
  refine ⟨fun i => ?_, fun l => ?_⟩
  · rw [Views.view_dropLock, Views.view_dropLock]; exact p.1 _
  · by_cases h : l = a
    · subst l; rw [Views.lock_dropLock_self, Views.lock_dropLock_self]; exact ViewEq.refl _
    · rw [Views.lock_dropLock_of_ne _ h, Views.lock_dropLock_of_ne _ h]; exact p.2 _

namespace Proofs
open CASChoice

abbrev Cfg (A X : Type) [DecidableEq A] [Infinite A] [Nominal A X] := CASChoice.Pool A X × Views A
variable [Infinite A] {X : Type} [Nominal A X]
    {c c' d : Cfg A X} {m n m' : Mem A} {B : Finset A}

@[expose] def Link (G : Finset A) (c : Cfg A X) (m : Mem A) (d : Cfg A X) (n : Mem A) : Prop :=
  c.1 = d.1 ∧ ViewsEq G c.2 d.2 ∧ MemEq G m n

theorem Link.symm (h : Link G c m d n) : Link G d n c m :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem Link.step (h : Link G c m d n) (hs : RPoolStep (machine A) c m B c' m')
    (fr : Disjoint B (G ∪ supp n ∪ supp d.2)) :
    ∃ d' n', RPoolStep (machine A) d n B d' n' ∧ Link G c' m' d' n' := by
  obtain ⟨σ, v⟩ := c
  obtain ⟨τ, w⟩ := d
  obtain ⟨eq, p, e⟩ := h
  change σ = τ at eq
  subst τ
  have fw := fr.mono_right Finset.subset_union_right
  have fn := (fr.mono_right Finset.subset_union_left).mono_right Finset.subset_union_right
  have fg := (fr.mono_right Finset.subset_union_left).mono_right Finset.subset_union_left
  cases hs with
  | base tr act fresh _ =>
    obtain ⟨T, n', s, q, e'⟩ := action e (p.1 _) fg fn
      (fw.mono_right (Views.supp_view_subset w _)) act
    exact ⟨_, _, .base tr s fresh fw, rfl, p.put _ q, e'⟩
  | fork tr fresh _ _ =>
    exact ⟨_, _, .fork tr fresh (Finset.disjoint_singleton_left.mp fw)
      (Finset.disjoint_singleton_left.mp fn), rfl, p.put _ (p.1 _), e⟩
  | join tr ready =>
    exact ⟨_, _, .join tr ready, rfl, (p.put _ ((p.1 _).sup (p.1 _))).drop _, e⟩
  | detach tr ok => exact ⟨_, _, .detach tr ok, rfl, p, e⟩
  | newlock tr fresh _ _ =>
    exact ⟨_, _, .newlock tr fresh (Finset.disjoint_singleton_left.mp fw)
      (Finset.disjoint_singleton_left.mp fn), rfl, p.store _ (p.1 _), e⟩
  | acquire tr ok =>
    exact ⟨_, _, .acquire tr ok, rfl, (p.put _ ((p.1 _).sup (p.2 _))).take _, e⟩
  | release tr ok => exact ⟨_, _, .release tr ok, rfl, p.store _ (p.1 _), e⟩
  | destroy tr ok =>
    exact ⟨_, _, .destroy tr ok, rfl, (p.put _ ((p.1 _).sup (p.2 _))).take _, e⟩

theorem Link.fault (h : Link G c m d n) (f : RPoolFault (machine A) c m) :
    RPoolFault (machine A) d n := by
  obtain ⟨σ, v⟩ := c
  obtain ⟨τ, w⟩ := d
  obtain ⟨eq, p, e⟩ := h
  change σ = τ at eq
  subst τ
  cases f with
  | base tr fail => exact .base tr (fault_action e (p.1 _) fail)
  | join tr fail => exact .join tr fail
  | detach tr fail => exact .detach tr fail
  | acquire tr fail => exact .acquire tr fail
  | release tr fail => exact .release tr fail
  | destroy tr fail => exact .destroy tr fail

theorem Link.stuck (h : Link G c m d n) (f : RPoolStuck9BA (machine A) c m) :
    RPoolStuck9BA (machine A) d n := by
  rcases f with f | ⟨i, k, a, κ, tr, s⟩
  · exact .inl (h.1 ▸ f)
  · exact .inr ⟨i, k, a, κ, h.1 ▸ tr, blocked_action h.2.2 s⟩

end Proofs
end SSA.CASContinuation
