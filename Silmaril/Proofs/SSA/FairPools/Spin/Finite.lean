module

public import Silmaril.SSA.FairPools.Spin.Defs

/-! Abstract termination and progress for the two finite lock examples. -/

public section

namespace SSA.FairPools.Spin.Proofs
open Nom RAModelBridge RAModelBridge.Spin
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {root ℓ a : A}
  {s u : Scheduler A PUnit} {m v : Memory A} {B : Finset A} {n : ℕ}

abbrev acq (ℓ : A) : (thrSig A (RAModelBridge.Sig A)).Act := ⟨.inr .acquire, ℓ⟩
abbrev rel (ℓ : A) : (thrSig A (RAModelBridge.Sig A)).Act := ⟨.inr .release, ℓ⟩

/-- At most one release followed by at most one acquisition. -/
structure Phase (s : Scheduler A PUnit) (ℓ a : A) (n : ℕ) : Prop where
  trees : ∀ i t, s.tree i = some t →
    t = Tree.ret PUnit.unit ∨ (i = Thr.main ∧ t = Tree.op (acq ℓ) ∧ 1 ≤ n) ∨
      (i = Sum.inl a ∧ t = Tree.op (rel ℓ) ∧ 2 ≤ n)
  ready : n = 1 → s.lk.val ℓ = some .free
  owner : 2 ≤ n → s.lk.val ℓ = some .held ∧ s.tree (Sum.inl a) = some (Tree.op (rel ℓ))

private theorem ret_fs :
    HasSupp (𝔸 := A) (Tree.ret PUnit.unit : Tree (thrSig A (RAModelBridge.Sig A)).R PUnit) :=
  ⟨∅, Tree.supports_ret_iff.mpr fun _ _ => rfl⟩

private theorem decreases (h : Phase s ℓ a n) (hm : Move root s m B u v) :
    ∃ j, j < n ∧ Phase u ℓ a j := by
  cases hm with
  | base ht _ _ | fork ht _ _ | join ht _ | detach ht _ | newlock ht _ _ | destroy ht _ =>
    rcases h.trees _ _ ht with e | ⟨_,e,_⟩ | ⟨_,e,_⟩
    · exact (Tree.ret_ne_node _ _ _ e.symm).elim
    · cases (ActSig.Act.mk.inj (Tree.node_act_inj e)).1
    · cases (ActSig.Act.mk.inj (Tree.node_act_inj e)).1
  | acquire ht hl =>
    rcases h.trees _ _ ht with e | ⟨rfl,e,hn⟩ | ⟨_,e,_⟩
    · exact (Tree.ret_ne_node _ _ _ e.symm).elim
    · obtain rfl := eq_of_heq (ActSig.Act.mk.inj (Tree.node_act_inj e)).2
      obtain rfl := Tree.node_inj e
      have small : ¬ 2 ≤ n := fun hb => by rw [(h.owner hb).1] at hl; cases hl
      refine ⟨0, hn, ?_, by omega, by omega⟩
      intro i t hi
      rw [St.tree_setLock] at hi
      change (s.setTree Thr.main (Tree.ret PUnit.unit)).tree i = some t at hi
      by_cases he : i = Thr.main
      · rw [he, St.tree_setTree_self (St.main_mem_threads s) ret_fs] at hi
        exact .inl (Option.some.inj hi.symm)
      rw [St.tree_setTree_of_ne he] at hi
      rcases h.trees _ _ hi with e | ⟨e,_⟩ | ⟨_,_,e⟩
      · exact .inl e
      · exact (he e).elim
      · exact (small e).elim
    · cases (ActSig.Act.mk.inj (Tree.node_act_inj e)).1
  | release ht hl =>
    rcases h.trees _ _ ht with e | ⟨_,e,_⟩ | ⟨rfl,e,hn⟩
    · exact (Tree.ret_ne_node _ _ _ e.symm).elim
    · cases (ActSig.Act.mk.inj (Tree.node_act_inj e)).1
    · obtain rfl := eq_of_heq (ActSig.Act.mk.inj (Tree.node_act_inj e)).2
      obtain rfl := Tree.node_inj e
      refine ⟨1, hn, ?_, fun _ => FMap.val_insert_self _ _ _, by omega⟩
      intro i t hi
      rw [St.tree_setLock] at hi
      change (s.setTree (Sum.inl a) (Tree.ret PUnit.unit)).tree i = some t at hi
      by_cases he : i = Sum.inl a
      · rw [he, St.tree_setTree_self (St.mem_threads.mpr ⟨_, ht⟩) ret_fs] at hi
        exact .inl (Option.some.inj hi.symm)
      rw [St.tree_setTree_of_ne he] at hi
      rcases h.trees _ _ hi with e | ⟨e,h',_⟩ | ⟨e,_⟩
      · exact .inl e
      · exact .inr (.inl ⟨e,h',le_rfl⟩)
      · exact (he e).elim

theorem finite {c : Config A PUnit} (h : Phase c.pool ℓ a n) :
    ¬ RAModelBridge.Diverges root c := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    rintro ⟨I, hi, hn⟩
    rcases hn c hi with ⟨i, ht⟩ | ⟨B,d,hs,hd⟩
    · rcases h.trees i _ ht with e | ⟨_,e,_⟩ | ⟨_,e,_⟩
      · exact Tree.bot_ne_ret _ e
      · exact Tree.bot_ne_node _ _ e
      · exact Tree.bot_ne_node _ _ e
    obtain ⟨j, hj, he⟩ := decreases h hs.1
    exact ih j hj he ⟨I, hd, hn⟩

private theorem reaches {c d : Config A PUnit} (hr : RAModelBridge.Run root c B d)
    (h : Phase c.pool ℓ a n) : ∃ j, Phase d.pool ℓ a j := by
  induction hr generalizing n with
  | refl => exact ⟨n,h⟩
  | step hs _ ih =>
    obtain ⟨_,_,he⟩ := decreases h hs.1
    exact ih he

theorem moving {c : State A PUnit} (h : Phase c.pool ℓ a n) : Unblocked root c := by
  rintro B d hr ⟨⟨i,x,κ,_,_,ht,_⟩, hn⟩
  obtain ⟨j,hj⟩ := reaches (run_project hr) h
  have go {s m} (hm : Move root d.pool d.mem ∅ s m) : False := by
    obtain ⟨_,ha,_⟩ := advance_realize (c := d) (b := ⟨s,m,d.known ∪ ∅⟩)
      ⟨hm, Finset.disjoint_empty_left _, rfl⟩
    exact hn ⟨_,_,ha⟩
  rcases hj.trees _ _ ht with e | ⟨_,e,hpos⟩ | ⟨_,e,_⟩
  · exact Tree.ret_ne_node _ _ _ e.symm
  · obtain rfl := eq_of_heq (ActSig.Act.mk.inj (Tree.node_act_inj e)).2
    by_cases big : 2 ≤ j
    · exact go (.release (hj.owner big).2 (hj.owner big).1)
    · exact go (.acquire ht (hj.ready (by omega)))
  · cases (ActSig.Act.mk.inj (Tree.node_act_inj e)).1

end
end SSA.FairPools.Spin.Proofs
