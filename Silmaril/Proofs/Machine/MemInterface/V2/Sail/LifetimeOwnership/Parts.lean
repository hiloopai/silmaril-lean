module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Defs

/-! Extend the RangeOwnership argument for the pinned base rule to a growing domain. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs

open _root_.SSA Nom SepAlg Pool RAModelBridge
open Silmaril.X86.MemoryModel.Tso MixedScheduler RangeOwnership RaceUB
open scoped Pointwise ProdAlg

variable {X : Type} [Nominal Nat X] {s : Parts Nat X} {g : Piece} {o r : Rights}
  {root : Nat} {q : Site X} {w w' : Heap Nat} {D B : Finset Nat} {m : Mem}
  {i : Thr Nat} {k : (Sig Nat).Kind} {v : (Sig Nat).Arg k}
  {κ : (Sig Nat).Ret k → SchedulerRA.Tree X} {b : (Sig Nat).Ret k}

theorem adjust (inv : At root q m o) (same : ∀ x ∈ q.known, r x = o x) : At root q m r := by
  obtain ⟨w, g, D, s, eq, src, acc⟩ := inv
  refine ⟨w, g, D, s, eq, src, fun i t hi x hx => ?_⟩
  have live : i ∈ s.slots := by
    cases i with
    | thr t =>
      rw [Cfg.thr_mem_slots]; by_contra hn
      rw [Cfg.part, FMap.not_mem_dom_iff.mp hn] at hx
      exact Finset.notMem_empty _ hx
    | ent a =>
      rw [Cfg.ent_mem_slots]; by_contra hn
      rw [Cfg.part, FMap.not_mem_dom_iff.mp hn] at hx
      exact Finset.notMem_empty _ hx
    | lock l =>
      rw [Cfg.lock_mem_slots]; by_contra hn
      rw [Cfg.part, FMap.not_mem_dom_iff.mp hn] at hx
      exact Finset.notMem_empty _ hx
    | _ => cases hi
  obtain ⟨_, fit⟩ := src.rel.whole
  let _ : SepAlg Piece := (inferInstance : NomSepAlg Nat Piece).toSepAlg
  obtain ⟨_, _, hj⟩ := BigJoin.take (L := Piece) fit.prod live
  exact (same x (src.heap (Heap.dom_subset_supp _ (mem_dom_left hj.1 hx)))).trans (acc _ _ hi _ hx)

/-- Apply safety first with no peer heap. Then put the actor back into the separating product. -/
theorem owns (inv : SourceAt root q w g D s) (acc : Accounts s g o)
    (node : q.pool.tree i = some (SSA.Tree.node ⟨.inl k, v⟩ κ)) (x : Nat)
    (need : ∀ u, (Std.model Nat).Mt.step ⟨k, v⟩ u ≠ none → x ∈ u.dom) :
    x ∈ w.dom ∧ o x = .thread (tid root i) := by
  obtain ⟨_, _, p, hp, rfl, _⟩ := inv.rel.corr.node node (fun h => nomatch h)
  have hx := need p.1 ((inv.rel.safe _ _ _ hp).unfold.base _ _ _ rfl emp p.1 (join_emp _)).1
  obtain ⟨_, fit⟩ := inv.rel.whole
  let _ : SepAlg Piece := (inferInstance : NomSepAlg Nat Piece).toSepAlg
  obtain ⟨_, _, hj⟩ := BigJoin.take (L := Piece) fit.prod (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hp))
  rw [Cfg.part_thr_of hp] at hj
  have actor := acc (.thr (tid root i)) _ rfl
  rw [Cfg.part_thr_of hp] at actor
  exact ⟨mem_dom_left hj.1 hx, actor x hx⟩

/-- The new part may grow only at a fresh binder assigned to this issuer.
Every peer, including a stopped child and the frame, is unchanged. -/
theorem grow (inv : SourceAt root q w g D s) (acc : Accounts s g o)
    (node : q.pool.tree i = some (SSA.Tree.node ⟨.inl k, v⟩ κ))
    (go : (Std.model Nat).Mt.ActStep ⟨k, v⟩ w B b w') (fresh : Disjoint B q.known)
    (dom : w'.dom ⊆ w.dom ∪ B) (names : supp (𝔸 := Nat) (b, w') ⊆ q.known ∪ B)
    (assigned : ∀ x ∈ B, o x = .thread (tid root i)) (eq : SchedulerRA.agrees m w') :
    At root ⟨q.pool.setTree i (κ b), q.known ∪ B⟩ m o := by
  obtain ⟨hr, hD, hs, hw⟩ := inv
  obtain ⟨τ, fit⟩ := hr.whole
  have hc := hr.corr
  obtain ⟨v₁, f, p, hp, e, rfl⟩ := hc.node node (fun h => nomatch h)
  obtain rfl : v = v₁ := e.symm
  have hi := St.mem_threads.mpr ⟨_, node⟩
  let _ : SepAlg Piece := (inferInstance : NomSepAlg Nat Piece).toSepAlg
  obtain ⟨E, hE, hj⟩ := BigJoin.take (L := Piece) fit.prod (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hp))
  rw [Cfg.part_thr_of hp] at hj
  have safe := (hr.safe _ _ _ hp).unfold.base k v f rfl
  obtain ⟨h', hj', _⟩ := (safe E.1 w hj.1).2 B b w' go (fresh.mono_right hD)
  have st := Pool.Step.base (sem := (Std.thr Nat).sem) hp hE hj go hj'
  have fit' := (fitsAt_base fit hp hE hj hj' (f b)).2
  have rel := hr.of_step st (fresh.mono_right hD) ⟨τ, fit'⟩ fun sup =>
    (hc.mono3 _ _).setThr hi hp _ _ (sup _ _ _ (FMap.val_insert_self _ _ _))
  have old := hw.trans (Finset.subset_union_left (s₂ := B))
  have sub := Finset.union_subset old names
  have hs' := (st.supports Heap.w1 hs).mono (Finset.coe_subset.mpr
    (Finset.union_subset Finset.subset_union_left sub))
  have hw' : supp (𝔸 := Nat) w' ⊆ q.known ∪ B := by
    rw [supp_prod] at names
    exact Finset.subset_union_right.trans names
  refine ⟨w', g, _, _, eq, ⟨rel, Finset.union_subset (Finset.union_subset
    (hD.trans Finset.subset_union_left) sub) old, hs', hw'⟩, ?_⟩
  unfold Accounts
  rw [Cfg.part_setThr]
  intro j t ht x hx
  by_cases same : j = .thr (tid root i)
  · subst j
    rw [Function.update_self] at hx
    cases ht
    rcases Finset.mem_union.mp (dom (mem_dom_left hj' hx)) with hx₀ | made
    · rw [Heap.join_dom hj.1, Finset.mem_union] at hx₀
      have actor := acc (.thr (tid root i)) _ rfl
      rw [Cfg.part_thr_of hp] at actor
      exact actor x (hx₀.resolve_right (Heap.not_mem_right hj' hx))
    · exact assigned x made
  · rw [Function.update_of_ne same] at hx
    exact acc _ _ ht _ hx

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs
