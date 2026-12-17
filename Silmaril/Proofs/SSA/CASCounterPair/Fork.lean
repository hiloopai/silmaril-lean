module

public import Silmaril.Proofs.SSA.CASCounterPair.Allocate

/-! Freshness for the thread name includes the fresh address. -/

public section
namespace SSA.CASCounterPair.Proofs

open Nom RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A] (l : A) {B : Finset A}

private theorem code_support : supp (St.init (Tree.forget (contend l))) ⊆ {l} := by
  apply init_support
  apply Tree.forget_supports
  intro π fix
  rw [perm_contend, fix l (by simp)]

private theorem footprint (m : Mem A) (V : RA.View A) (t : ℕ) (ht : 0 < t)
    (hl : l ∉ supp m ∪ supp V) :
    supp (𝔸 := A) (wr m l t ht (.num 0) V) ∪ supp (Views.init (V.set l t)) = insert l (supp m ∪ supp V) := by
  rw [views_support]
  apply Finset.Subset.antisymm
  · apply Finset.union_subset
    · simpa only [Val.supp_num, Finset.empty_union] using supp_wr_subset m l t ht (.num 0) V
    · exact (RA.View.supp_set_subset V l t).trans (Finset.insert_subset_insert _ Finset.subset_union_right)
  · apply Finset.insert_subset
    · exact Finset.mem_union_right _ (RA.View.mem_supp.2 (by simpa using ht.ne'))
    apply Finset.union_subset
    · have free : l ∉ m.dom := fun h => hl (Finset.mem_union_left _ (m.dom_subset_supp h))
      exact (FMap.supp_subset_insert free _).trans Finset.subset_union_left
    · have e : V.ts l = 0 := by
        by_contra ne
        exact hl (Finset.mem_union_right _ (RA.View.mem_supp.2 ne))
      exact (RA.View.supp_subset_of_le (RA.View.le_set (by simp [e]))).trans Finset.subset_union_right

theorem ra_fork (m : Mem A) (V : RA.View A) (t : ℕ) (ht : 0 < t) (hl : l ∉ supp m ∪ supp V)
    {d : Pool A × Views A} {n : Mem A} :
    RPoolStep (Atomic.mach A) (St.init (Tree.forget (contend l)), Views.init (V.set l t))
      (wr m l t ht (.num 0) V) B d n ↔
      ∃ a, B = {a} ∧ a ∉ insert l (supp m ∪ supp V) ∧
        d = (Phase.race.pool l a, Phase.race.views V l a t) ∧ n = Phase.race.mem m V l t ht := by
  constructor
  · intro s
    cases s
    all_goals
      obtain ⟨rfl, eq⟩ := singleton (fork_supp l) ‹(St.init _).tree _ = _›
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj (eq.trans (fork l)))
      cases kinds
    cases Tree.node_inj (eq.trans (fork l))
    refine ⟨_, rfl, ?_, rfl, rfl⟩
    rw [← footprint l m V t ht hl, Finset.mem_union, not_or]
    exact ⟨by assumption, by assumption⟩
  · rintro ⟨a, rfl, ha, rfl, rfl⟩
    have ne : a ≠ l := fun e => ha (e ▸ Finset.mem_insert_self ..)
    rw [← footprint l m V t ht hl, Finset.mem_union, not_or] at ha
    exact .fork ((St.tree_init_main (fork_supp l)).trans (congrArg some (fork l)))
      (fun h => ne (Finset.mem_singleton.1 (code_support l h))) ha.2 ha.1

theorem sc_fork (h : Heap A) (hl : l ∉ supp h) {d : Pool A} {g : Heap A} :
    (strong A).PoolStep (St.init (Tree.forget (contend l))) (h.set l (.num 0)) B d g ↔
      ∃ a, B = {a} ∧ a ∉ insert l (supp h) ∧ d = Phase.race.pool l a ∧ g = Phase.race.heap h l := by
  have fp : supp (𝔸 := A) (h.set l (.num 0)) = insert l (supp h) := by
    rw [Heap.supp_set_fresh (fun e => hl (h.dom_subset_supp e)), Val.supp_num]
    simp
  constructor
  · intro s
    cases s
    all_goals
      obtain ⟨rfl, eq⟩ := singleton (fork_supp l) ‹(St.init _).tree _ = _›
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj (eq.trans (fork l)))
      cases kinds
    cases Tree.node_inj (eq.trans (fork l))
    exact ⟨_, rfl, by rwa [← fp], rfl, rfl⟩
  · rintro ⟨a, rfl, ha, rfl, rfl⟩
    have ne : a ≠ l := fun e => ha (e ▸ Finset.mem_insert_self ..)
    exact .fork ((St.tree_init_main (fork_supp l)).trans (congrArg some (fork l)))
      (fun hx => ne (Finset.mem_singleton.1 (code_support l hx))) (fp.symm ▸ ha)

end SSA.CASCounterPair.Proofs
