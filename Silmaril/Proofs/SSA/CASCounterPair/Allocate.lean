module

public import Silmaril.Proofs.SSA.CASCounterPair.Actors

/-! No ambient chain or currency assumptions. Only the allocation
site's own new history will be accessed. -/

public section
namespace SSA.CASCounterPair.Proofs

open Nom RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A] {B : Finset A}

theorem init_support {u : Code A} {D : Finset A} (hs : Supports (↑D : Set A) u) :
    supp (St.init u) ⊆ D := by
  apply Nom.supp_subset
  intro π fix
  rw [St.init, St.smul_mk, Tree.smul_fs, hs π fix, FMap.smul_empty, FMap.smul_empty]

theorem views_support (V : RA.View A) : supp (𝔸 := A) (Views.init V) = supp V := by
  unfold Views.init Views.mk
  erw [supp_prod, supp_prod, FMap.supp_empty, Finset.union_empty]

theorem ra_alloc (m : Mem A) (V : RA.View A) {d : Pool A × Views A} {n : Mem A} :
    RPoolStep (Atomic.mach A) (St.init (program A), Views.init V) m B d n ↔
      ∃ l t, ∃ ht : 0 < t, B = {l} ∧ l ∉ supp m ∪ supp V ∧
        d = (St.init (Tree.forget (contend l)), Views.init (V.set l t)) ∧
        n = wr m l t ht (.num 0) V := by
  constructor
  · intro s
    cases s
    all_goals
      obtain ⟨rfl, eq⟩ := singleton supported ‹(St.init _).tree _ = _›
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj (eq.trans start))
      cases kinds
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj (eq.trans start)
    obtain ⟨_, step, mem, sub, _⟩ := ‹(Atomic.mach A).ActStep ..›
    obtain ⟨e, hm, _, hv, t, ht, rfl, rfl⟩ := RAV.alloc_mem step mem sub
    exact ⟨_, t, ht, e, fun h => (Finset.mem_union.1 h).elim hm hv, rfl, rfl⟩
  · rintro ⟨l, t, ht, rfl, hl, rfl, rfl⟩
    simp only [Finset.mem_union, not_or] at hl
    have act : (Atomic.mach A).ActStep ⟨.inr .allocAt, (.num 0, V)⟩ m {l}
        (l, V.set l t) (wr m l t ht (.num 0) V) := by
      refine ⟨_, (Atomic.step_allocAt ..).trans (RAV.step_alloc ..),
        ⟨l, t, ht, hl.1, by simp [Val.supp_num], hl.2, rfl⟩, ?_, Finset.disjoint_singleton_left.mpr hl.1⟩
      change {l} ⊆ supp ((l, V.set l t), wr m l t ht (.num 0) V)
      rw [supp_prod, supp_prod, supp_name]
      exact Finset.subset_union_left.trans Finset.subset_union_left
    refine .base ((St.tree_init_main supported).trans (congrArg some start)) act ?_ ?_
    · rw [Finset.subset_empty.mp (init_support closed)]; simp
    · rw [views_support]; exact Finset.disjoint_singleton_left.mpr hl.2

theorem sc_alloc (h : Heap A) {d : Pool A} {g : Heap A} :
    (strong A).PoolStep (St.init (program A)) h B d g ↔
      ∃ l, B = {l} ∧ l ∉ supp h ∧ d = St.init (Tree.forget (contend l)) ∧ g = h.set l (.num 0) := by
  constructor
  · intro s
    cases s
    all_goals
      obtain ⟨rfl, eq⟩ := singleton supported ‹(St.init _).tree _ = _›
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj (eq.trans start))
      cases kinds
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj (eq.trans start)
    obtain ⟨_, step, mem, sub, hd⟩ := ‹(strong A).ActStep ..›
    obtain ⟨e, hl, _, rfl⟩ := Std.alloc_memD16 step mem sub (by simp [Val.supp_num]) hd
    exact ⟨_, e, hl, rfl, rfl⟩
  · rintro ⟨l, rfl, hl, rfl, rfl⟩
    have act : (strong A).ActStep ⟨.inr .allocAt, .num 0⟩ h {l} l (h.set l (.num 0)) := by
      refine ⟨_, rfl, ⟨l, hl, by simp [Val.supp_num], rfl⟩, ?_, Finset.disjoint_singleton_left.mpr hl⟩
      erw [supp_prod, supp_name]
      exact Finset.subset_union_left
    exact .base ((St.tree_init_main supported).trans (congrArg some start)) act
      (by rw [Finset.subset_empty.mp (init_support closed)]; simp)

end SSA.CASCounterPair.Proofs
