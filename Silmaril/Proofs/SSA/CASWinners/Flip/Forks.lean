module

public import Silmaril.Proofs.SSA.CASWinners.Flip.Orders

public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {out : Val A → X} {m : Mem A} {V : RA.View A} {l : A} {x : X}

private theorem forks (support : HasSupp (race out l)) (seen : 1 ≤ V.ts l)
    (e : m.val l = some ⟨Hist.one 1 Nat.zero_lt_one (.num 0, V)⟩)
    (result : x = out (.num 1) ∨ x = out (.num 2)) :
    Can (St.init (race out l), Views.init V) m x := by
  let σ := St.init (race out l)
  let vs := Views.init V
  obtain ⟨a, fresh⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) σ ∪ supp vs ∪ supp m)
  simp only [Finset.mem_union, not_or] at fresh
  have h₁ := St.tree_init_main support
  apply Can.prev (.fork h₁ fresh.1.1 fresh.1.2 fresh.2)
  let second : Program A X := Tree.node ⟨.inr .fork, PUnit.unit⟩
    (Sum.elim (collect out l a) (fun _ => child l (.num 2)))
  let σ₁ := (σ.setTree Thr.main second).addThr a (child l (.num 1))
  let vs₁ := vs.setView (.inl a) V
  have h₂ : σ₁.tree Thr.main = some second :=
    (St.tree_addThr_of_ne Sum.inr_ne_inl _).trans
      (St.tree_setTree_self σ.main_mem_threads (hasSupp_sub support (.inl a)))
  obtain ⟨b, fb⟩ := Infinite.exists_notMem_finset (insert a (supp (𝔸 := A) σ₁ ∪ supp vs₁ ∪ supp m))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at fb
  apply Can.prev (.fork h₂ fb.2.1.1 fb.2.1.2 fb.2.2)
  let σ₂ := (σ₁.setTree Thr.main (collect out l a b)).addThr b (child l (.num 2))
  let vs₂ := vs₁.setView (.inl b) V
  have ne : a ≠ b := Ne.symm fb.1
  have sep : (Sum.inl a : Thr A) ≠ .inl b := fun h => ne (Sum.inl.inj h)
  have main : σ₂.tree Thr.main = some (collect out l a b) :=
    (St.tree_addThr_of_ne Sum.inr_ne_inl _).trans
      (St.tree_setTree_self σ₁.main_mem_threads (hasSupp_sub (St.hasSupp_tree h₂) (.inl b)))
  have ca : σ₂.tree (.inl a) = some (child l (.num 1)) :=
    (St.tree_addThr_of_ne sep _).trans ((St.tree_setTree_of_ne Sum.inl_ne_inr _).trans
      (St.tree_addThr_self _ _ (hasSupp_sub support (.inr .unit))))
  have cb : σ₂.tree (.inl b) = some (child l (.num 2)) :=
    St.tree_addThr_self _ _ (hasSupp_sub (St.hasSupp_tree h₂) (.inr .unit))
  have ma : σ₂.mode a = some .joinable := by
    simp only [σ₂, σ₁, St.mode_addThr_of_ne ne, St.mode_setTree, St.mode_addThr_self]
  have mb : σ₂.mode b = some .joinable := St.mode_addThr_self ..
  have dom : σ₂.thr.dom ⊆ {a, b} := by
    rw [show σ₂.thr.dom = insert b (insert a σ.thr.dom) by
      simp only [σ₂, σ₁, St.thr_dom_addThr, St.thr_dom_setTree]]
    change insert b (insert a (∅ : Finset A)) ⊆ {a, b}
    rw [Finset.insert_empty]
    rw [Finset.pair_comm]
  have va : 1 ≤ (vs₂.view (.inl a)).ts l := by
    unfold vs₂ vs₁
    rw [Views.view_setView_of_ne _ sep, Views.view_setView_self]; exact seen
  have vb : 1 ≤ (vs₂.view (.inl b)).ts l := by
    unfold vs₂; rw [Views.view_setView_self]; exact seen
  change Can (σ₂, vs₂) m x
  cases result with
  | inl r => rw [r]; exact ordered main dom ma mb ne (.inl ⟨rfl, rfl⟩) ca cb (by simp) e seen va vb
  | inr r => rw [r]; exact ordered main dom ma mb ne (.inr ⟨rfl, rfl⟩) cb ca (by simp) e seen vb va

theorem possible (support : HasSupp (program out)) (result : x = out (.num 1) ∨ x = out (.num 2)) :
    ∃ B U n, RPoolExitsV (Atomic.mach A) (St.init (program out), Views.init V) m B x U n := by
  let σ := St.init (program out)
  let vs := Views.init V
  obtain ⟨l, fresh⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) σ ∪ supp vs ∪ supp m ∪ supp V)
  simp only [Finset.mem_union, not_or] at fresh
  let n := wr m l 1 Nat.zero_lt_one (.num 0) V
  have step : (Atomic.mach A).ActStep ⟨.inr .allocAt, (.num 0, V)⟩ m {l} (l, V.set l 1) n := by
    refine ⟨_, RAV.step_alloc _ V m, ⟨l, 1, Nat.zero_lt_one, fresh.1.2, ?_, fresh.2, rfl⟩,
      ?_, Finset.disjoint_singleton_left.mpr fresh.1.2⟩
    · rw [Val.supp_num]; simp
    · change {l} ⊆ supp (𝔸 := A) ((l, V.set l 1), n)
      rw [supp_prod, supp_prod, supp_name]
      exact Finset.subset_union_left.trans Finset.subset_union_left
  apply Can.prev (.base (𝒱 := vs) (St.tree_init_main support) step
    (Finset.disjoint_singleton_left.mpr fresh.1.1.1) (Finset.disjoint_singleton_left.mpr fresh.1.1.2))
  exact forks (V := V.set l 1) (hasSupp_sub support l) (by simp) (FMap.val_insert_self ..) result

end SSA.CASWinners.Flip.Proofs
