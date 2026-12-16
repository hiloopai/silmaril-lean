module

public import Silmaril.Proofs.SSA.CASWinners.Flip.Plan

public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A] [Nominal A X] {σ : St A (Atomic.asig A) X}
    {vs : Views A} {m : Mem A} {l a : A} {o : Option A} {D B : Finset A} {u : Program A X}

theorem Roster.parent (h : Roster o σ D B) : Roster o (σ.setTree Thr.main u) D B where
  dom := (St.thr_dom_setTree ..).trans h.dom
  sub := h.sub
  mode := by simpa only [St.mode_setTree] using h.mode
  busy := by simpa only [St.tree_setTree_of_ne Sum.inl_ne_inr] using h.busy
  ended := by simpa only [St.tree_setTree_of_ne Sum.inl_ne_inr] using h.ended

theorem Roster.fork (h : Roster (some l) σ D B) {d : Val A}
    (hs : HasSupp (child (X := X) l d)) :
    Roster (some l) (σ.addThr a (child l d)) (insert a D) (insert a B) where
  dom := by rw [St.thr_dom_addThr, h.dom]
  sub := Finset.insert_subset_insert a h.sub
  mode := by
    intro b hb
    by_cases eq : b = a
    · subst b; exact St.mode_addThr_self ..
    · rw [St.mode_addThr_of_ne eq]; exact h.mode b ((Finset.mem_insert.1 hb).resolve_left eq)
  busy := by
    intro b hb
    by_cases eq : b = a
    · subst b; exact ⟨l, d, rfl, St.tree_addThr_self _ _ hs⟩
    · rw [St.tree_addThr_of_ne (Sum.inl_injective.ne eq)]
      exact h.busy b ((Finset.mem_insert.1 hb).resolve_left eq)
  ended := by
    intro b hb nb
    simp only [Finset.mem_insert, not_or] at nb
    rw [St.tree_addThr_of_ne (Sum.inl_injective.ne nb.1)]
    exact h.ended b ((Finset.mem_insert.1 hb).resolve_left nb.1) nb.2

theorem Roster.finish (h : Roster o σ D B) (active : a ∈ B) (hs : HasSupp (endedChild (A := A) (X := X))) :
    Roster o (σ.setTree (.inl a) endedChild) D (B.erase a) where
  dom := by rw [St.thr_dom_setTree, h.dom]
  sub := (Finset.erase_subset _ _).trans h.sub
  mode := by simpa only [St.mode_setTree] using h.mode
  busy := by
    intro b hb
    obtain ⟨ne, mem⟩ := Finset.mem_erase.1 hb
    rw [St.tree_setTree_of_ne (Sum.inl_injective.ne ne)]
    exact h.busy b mem
  ended := by
    intro b hb nb
    by_cases eq : b = a
    · subst b; exact St.tree_setTree_self (St.inl_mem_threads.2 (h.dom.symm ▸ h.sub active)) hs
    · rw [St.tree_setTree_of_ne (Sum.inl_injective.ne eq)]
      exact h.ended b hb (fun mem => nb (Finset.mem_erase.2 ⟨eq, mem⟩))

theorem Roster.join (h : Roster o σ D B) (inactive : a ∉ B) :
    Roster o (σ.dropThr a) (D.erase a) B where
  dom := by rw [St.thr_dom_dropThr, h.dom]
  sub := fun b hb => Finset.mem_erase.2 ⟨fun eq => inactive (eq ▸ hb), h.sub hb⟩
  mode := by
    intro b hb
    rw [St.mode_dropThr_of_ne (Finset.mem_erase.1 hb).1]; exact h.mode b (Finset.mem_erase.1 hb).2
  busy := by
    intro b hb
    have ne : b ≠ a := fun eq => inactive (eq ▸ hb)
    rw [St.tree_dropThr_of_ne (Sum.inl_injective.ne ne)]; exact h.busy b hb
  ended := by
    intro b hb nb
    rw [St.tree_dropThr_of_ne (Sum.inl_injective.ne (Finset.mem_erase.1 hb).1)]
    exact h.ended b (Finset.mem_erase.1 hb).2 nb

theorem Roster.inactive (h : Roster o σ D B) (ready : σ.JoinReady a) : a ∉ B := by
  intro busy
  obtain ⟨_, _, _, tree⟩ := h.busy a busy
  obtain ⟨_, _, here, ended⟩ := St.joinReady_iff.1 ready
  cases Option.some.inj (here.symm.trans tree)
  exact (σ.enabledT_node Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr).1 ended

end SSA.CASWinners.Flip.Proofs
