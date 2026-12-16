module

public import Silmaril.Proofs.SSA.CASWinners.Flip.Return

public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV CASOutcomes
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {out : Val A → X} {m : Mem A} {V : RA.View A} {l a b i j : A} {d c : Val A}
    {σ : St A (Atomic.asig A) X} {vs : Views A}

private noncomputable def stop : Program A X :=
  Tree.node ⟨.inr .stop, PUnit.unit⟩ PEmpty.elim

omit [Infinite A] in
private theorem ready (st : σ.tree (.inl i) = some stop) (mode : σ.mode i = some .joinable) :
    σ.JoinReady i :=
  St.joinReady_iff.2 ⟨mode, _, st, .inr ⟨_, rfl⟩⟩

theorem ordered (main : σ.tree Thr.main = some (collect out l a b))
    (dom : σ.thr.dom ⊆ {a, b}) (ma : σ.mode a = some .joinable) (mb : σ.mode b = some .joinable)
    (ne : a ≠ b) (order : (i = a ∧ j = b) ∨ (i = b ∧ j = a))
    (hi : σ.tree (.inl i) = some (child l d)) (hj : σ.tree (.inl j) = some (child l c))
    (diff : d ≠ .num 0) (e : m.val l = some ⟨Hist.one 1 Nat.zero_lt_one (.num 0, V)⟩)
    (seen : 1 ≤ (vs.view Thr.main).ts l) (vi : 1 ≤ (vs.view (.inl i)).ts l)
    (vj : 1 ≤ (vs.view (.inl j)).ts l) : Can (σ, vs) m (out d) := by
  have sep : (Sum.inl j : Thr A) ≠ .inl i := by
    rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ne, ne.symm]
  let U := Atomic.casVw l (vs.view (.inl i)) (.num 0, V) 1
  let H := (Hist.one 1 Nat.zero_lt_one (.num 0, V)).add 2 (by decide) (d, U)
  let n := m.insert l ⟨H⟩
  have steps : Step l (.num 0) d (vs.view (.inl i)) m (.inr .unit) U n ∧
      Step l (.num 0) c (vs.view (.inl j)) n (.inl d) (vs.view (.inl j) ⊔ U) n :=
    (contenders_iff e diff).2 ⟨vi, vj, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply Can.prev (.base hi steps.1 (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _))
  let s := σ.setTree (.inl i) stop
  let v := vs.setView (.inl i) U
  have next : s.tree (.inl j) = some (child l c) := (St.tree_setTree_of_ne sep _).trans hj
  have miss : Step l (.num 0) c (v.view (.inl j)) n (.inl d) (vs.view (.inl j) ⊔ U) n := by
    rw [show v.view _ = _ from Views.view_setView_of_ne vs sep U]; exact steps.2
  apply Can.prev (.base next miss (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _))
  let f := s.setTree (.inl j) stop
  have si : f.tree (.inl i) = some stop := (St.tree_setTree_of_ne sep.symm _).trans
    (St.tree_setTree_self (St.mem_threads.2 ⟨_, hi⟩) (hasSupp_sub (St.hasSupp_tree hi) (.inr .unit)))
  have sj : f.tree (.inl j) = some stop :=
    St.tree_setTree_self (St.mem_threads.2 ⟨_, next⟩) (hasSupp_sub (St.hasSupp_tree next) (.inl d))
  have stopped : f.tree (.inl a) = some stop ∧ f.tree (.inl b) = some stop := by
    rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨si, sj⟩
    · exact ⟨sj, si⟩
  have loc : n.val l = some ⟨H⟩ := FMap.val_insert_self ..
  have last : H.lastVal = d := Hist.lastVal_add _ _ _ (by simp)
  have first : H.firstTs = 1 := (Hist.firstTs_add _ _ (by simp)).trans (Hist.firstTs_one ..)
  change Can (f, _) n (out d)
  rw [← last]
  apply collect_returns (a := a) (b := b) (e := loc) (ne := ne)
  · exact (St.tree_setTree_of_ne Sum.inr_ne_inl _).trans ((St.tree_setTree_of_ne Sum.inr_ne_inl _).trans main)
  · simpa [f, s, St.thr_dom_setTree] using dom
  · exact ready stopped.1 (by simpa [f, s, St.mode_setTree] using ma)
  · exact ready stopped.2 (by simpa [f, s, St.mode_setTree] using mb)
  · rw [first]; exact seen

end SSA.CASWinners.Flip.Proofs
