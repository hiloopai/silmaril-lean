module

public import Silmaril.Proofs.SSA.CASTimestampCollapse.Action
import Silmaril.SSA.CASWinners.Interval.Thms

/-! Replay interference after the extra publication, including newly forked threads. -/

public section
namespace SSA.CASTimestampCollapse.Proofs

open Nom RAV CASViewRefinement
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {l : A} {k : ℕ} {c d d' : Config A X} {m n p : Mem A} {B : Finset A}

private theorem all_past (st : RPoolStep (Atomic.mach A) d n B d' p)
    (past : ∀ i ∈ d.1.threads, k < (d.2.view i).ts l) :
    ∀ i ∈ d'.1.threads, k < (d'.2.view i).ts l := by
  intro i after
  by_cases before : i ∈ d.1.threads
  · exact (past i before).trans_le (CASWinners.pool_view_le st before after l)
  cases st with
  | @fork σ v j _ _ a tr =>
    simp only [St.threads_addThr, St.threads_setTree, Finset.mem_insert] at after
    rcases after with rfl | old
    · rw [Views.view_setView_self]
      exact past j (St.mem_threads.mpr ⟨_, tr⟩)
    · exact (before old).elim
  | join =>
    rw [St.threads_dropThr, St.threads_setTree] at after
    exact (before (Finset.mem_of_mem_erase after)).elim
  | base | detach | newlock | acquire | release | destroy =>
    simp only [St.threads_detach, St.threads_setLock, St.threads_dropLock, St.threads_setTree] at after
    exact (before after).elim

/-- A single step above replays below if the lower configuration has no immediate fault. -/
theorem pool_step (h : Shift l k c m d n) (safe : ¬ RPoolFault (Atomic.mach A) c m)
    (hs : RPoolStep (Atomic.mach A) d n B d' p) :
    ∃ c' q, RPoolStep (Atomic.mach A) c m B c' q ∧ Shift l k c' q d' p := by
  obtain ⟨σ, v⟩ := c
  obtain ⟨τ, w⟩ := d
  obtain ⟨eq, hv, hm, past⟩ := h
  change σ = τ at eq
  subst τ
  have sv := views_supp hv
  have next := all_past hs past
  cases hs with
  | base tr act fr fv =>
    obtain ⟨_, _, step, hu, hn⟩ := action_step _ _ (view_saved hv _) (past _ (St.mem_threads.mpr ⟨_, tr⟩)) hm
      (fun hf => safe (.base tr hf)) act
    exact ⟨_, _, .base tr step fr (fv.mono_right sv), rfl, put hv _ hu, hn, next⟩
  | @fork _ _ i _ _ a tr fr fv fm =>
    exact ⟨_, _, .fork tr fr (fun e => fv (sv e)) (fun e => fm (memory_supp hm e)),
      rfl, put hv (.inl a) (view_saved hv i), hm, next⟩
  | join tr ok => exact ⟨_, _, .join tr ok, rfl, collect_child hv _ _, hm, next⟩
  | detach tr ok => exact ⟨_, _, .detach tr ok, rfl, hv, hm, next⟩
  | newlock tr fr fv fm =>
    exact ⟨_, _, .newlock tr fr (fun e => fv (sv e)) (fun e => fm (memory_supp hm e)),
      rfl, store hv _ (view_saved hv _), hm, next⟩
  | acquire tr ok => exact ⟨_, _, .acquire tr ok, rfl, collect hv _ _, hm, next⟩
  | release tr ok => exact ⟨_, _, .release tr ok, rfl, store hv _ (view_saved hv _), hm, next⟩
  | destroy tr ok => exact ⟨_, _, .destroy tr ok, rfl, collect hv _ _, hm, next⟩

theorem pool_fault (h : Shift l k c m d n) (fault : RPoolFault (Atomic.mach A) d n) :
    RPoolFault (Atomic.mach A) c m := by
  obtain ⟨σ, v⟩ := c
  obtain ⟨τ, w⟩ := d
  obtain ⟨eq, hv, hm, past⟩ := h
  change σ = τ at eq
  subst τ
  cases fault with
  | base tr fail =>
    refine .base tr ?_
    by_contra ok
    exact action_safe _ _ (view_saved hv _) (past _ (St.mem_threads.mpr ⟨_, tr⟩)) hm ok fail
  | join tr fail => exact .join tr fail
  | detach tr fail => exact .detach tr fail
  | acquire tr fail => exact .acquire tr fail
  | release tr fail => exact .release tr fail
  | destroy tr fail => exact .destroy tr fail

end SSA.CASTimestampCollapse.Proofs
