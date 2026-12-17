module

public import Silmaril.Proofs.SSA.CASViewRefinement.Action

/-! Simulating Neel Krishnaswami's RA pool with exactly the same private names. -/

public section
namespace SSA.CASViewRefinement.Proofs

open Nom RAV
variable {A : Type} {v w : Views A} {V W : RA.View A}

private theorem get_le {x y : Option (RA.View A)} (h : Option.Rel (· ≤ ·) x y) :
    x.getD RA.View.zero ≤ y.getD RA.View.zero := by
  cases h with
  | none => exact le_rfl
  | some p => exact p

theorem view_le (p : ViewsLe v w) (i : Thr A) : v.view i ≤ w.view i := by
  cases i with
  | inl a => exact get_le (p.thr a)
  | inr _ => exact p.main

variable [DecidableEq A] {f g : FMap A (RA.View A)}

private theorem put_map (p : ∀ a, Option.Rel (· ≤ ·) (f.val a) (g.val a))
    (q : V ≤ W) (a b : A) : Option.Rel (· ≤ ·) ((f.insert a V).val b) ((g.insert a W).val b) := by
  by_cases eq : b = a
  · subst b
    rw [FMap.val_insert_self, FMap.val_insert_self]
    exact .some q
  · rw [FMap.val_insert_of_ne _ eq, FMap.val_insert_of_ne _ eq]
    exact p b

private theorem drop_map (p : ∀ a, Option.Rel (· ≤ ·) (f.val a) (g.val a))
    (a b : A) : Option.Rel (· ≤ ·) ((f.erase a).val b) ((g.erase a).val b) := by
  by_cases eq : b = a
  · subst b
    rw [FMap.val_erase_self, FMap.val_erase_self]
    exact .none
  · rw [FMap.val_erase_of_ne _ eq, FMap.val_erase_of_ne _ eq]
    exact p b

private theorem put (p : ViewsLe v w) (i : Thr A) (q : V ≤ W) :
    ViewsLe (v.setView i V) (w.setView i W) := by
  cases i with
  | inl a => exact ⟨p.main, put_map p.thr q a, p.lk⟩
  | inr _ => exact ⟨q, p.thr, p.lk⟩

private theorem store (p : ViewsLe v w) (a : A) (q : V ≤ W) :
    ViewsLe (v.setLock a V) (w.setLock a W) :=
  ⟨p.main, p.thr, put_map p.lk q a⟩

private theorem collect (p : ViewsLe v w) (i : Thr A) (a : A) :
    ViewsLe ((v.setView i (v.view i ⊔ v.lock a)).dropLock a)
      ((w.setView i (w.view i ⊔ w.lock a)).dropLock a) := by
  have q := put p i (join_le (view_le p i) (get_le (p.lk a)))
  exact ⟨q.main, q.thr, drop_map q.lk a⟩

private theorem collect_child (p : ViewsLe v w) (i : Thr A) (a : A) :
    ViewsLe ((v.setView i (v.view i ⊔ v.view (.inl a))).dropThr a)
      ((w.setView i (w.view i ⊔ w.view (.inl a))).dropThr a) := by
  have q := put p i (join_le (view_le p i) (view_le p (.inl a)))
  exact ⟨q.main, drop_map q.thr a, q.lk⟩

variable [Infinite A]

private theorem map_supp (p : ∀ a, Option.Rel (· ≤ ·) (f.val a) (g.val a)) :
    supp (𝔸 := A) f ⊆ supp g := by
  have entry : ∀ a V, f.val a = some V → ∃ W, g.val a = some W ∧ V ≤ W := by
    intro a V e
    have q := p a
    rw [e] at q
    generalize g.val a = z at q ⊢
    cases q with | some h => exact ⟨_, rfl, h⟩
  intro x hx
  rcases FMap.mem_supp.mp hx with dom | ⟨a, V, e, hx⟩
  · obtain ⟨V, e⟩ := FMap.mem_dom_iff.mp dom
    obtain ⟨W, eq, _⟩ := entry x V e
    exact g.dom_subset_supp (FMap.mem_dom_of_eq_some eq)
  · obtain ⟨W, eq, hw⟩ := entry a V e
    exact FMap.supp_val_subset eq (RA.View.supp_subset_of_le hw hx)

private theorem views_supp (p : ViewsLe v w) : supp (𝔸 := A) v ⊆ supp w := by
  change supp (𝔸 := A) (v.main, v.thr, v.lk) ⊆ supp (w.main, w.thr, w.lk)
  simp only [supp_prod]
  exact Finset.union_subset_union (RA.View.supp_subset_of_le p.main)
    (Finset.union_subset_union (map_supp p.thr) (map_supp p.lk))

variable {X : Type} [Nominal A X] {c d d' : Config A X} {m n p : Mem A} {B : Finset A}

/-- A single step above replays below if the lower configuration has no immediate fault. -/
theorem pool_step (h : Below c m d n) (safe : ¬ RPoolFault (Atomic.mach A) c m)
    (hs : RPoolStep (Atomic.mach A) d n B d' p) :
    ∃ c' q, RPoolStep (Atomic.mach A) c m B c' q ∧ Below c' q d' p := by
  obtain ⟨σ, v⟩ := c
  obtain ⟨τ, w⟩ := d
  obtain ⟨eq, hv, hm⟩ := h
  change σ = τ at eq
  subst τ
  have sv := views_supp hv
  cases hs with
  | base tr act fr fv =>
    obtain ⟨_, _, step, hu, hn⟩ := action_step _ _ (view_le hv _) hm
      (fun hf => safe (.base tr hf)) act
    exact ⟨_, _, .base tr step fr (fv.mono_right sv), rfl, put hv _ hu, hn⟩
  | @fork _ _ i _ _ a tr fr fv fm =>
    exact ⟨_, _, .fork tr fr (fun e => fv (sv e)) (fun e => fm (hm.supp_subset e)),
      rfl, put hv (.inl a) (view_le hv i), hm⟩
  | join tr ok => exact ⟨_, _, .join tr ok, rfl, collect_child hv _ _, hm⟩
  | detach tr ok => exact ⟨_, _, .detach tr ok, rfl, hv, hm⟩
  | newlock tr fr fv fm =>
    exact ⟨_, _, .newlock tr fr (fun e => fv (sv e)) (fun e => fm (hm.supp_subset e)),
      rfl, store hv _ (view_le hv _), hm⟩
  | acquire tr ok => exact ⟨_, _, .acquire tr ok, rfl, collect hv _ _, hm⟩
  | release tr ok => exact ⟨_, _, .release tr ok, rfl, store hv _ (view_le hv _), hm⟩
  | destroy tr ok => exact ⟨_, _, .destroy tr ok, rfl, collect hv _ _, hm⟩

theorem pool_fault (h : Below c m d n) (fault : RPoolFault (Atomic.mach A) d n) :
    RPoolFault (Atomic.mach A) c m := by
  obtain ⟨σ, v⟩ := c
  obtain ⟨τ, w⟩ := d
  obtain ⟨eq, hv, hm⟩ := h
  change σ = τ at eq
  subst τ
  cases fault with
  | base tr fail =>
    refine .base tr ?_
    by_contra ok
    exact action_safe _ _ (view_le hv _) hm ok fail
  | join tr fail => exact .join tr fail
  | detach tr fail => exact .detach tr fail
  | acquire tr fail => exact .acquire tr fail
  | release tr fail => exact .release tr fail
  | destroy tr fail => exact .destroy tr fail

end SSA.CASViewRefinement.Proofs
