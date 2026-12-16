module

public import Silmaril.Proofs.SSA.CASWinners.Flip.Invariant

@[expose] public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {out : Val A → X} {m n : Mem A} {V U : RA.View A} {B : Finset A}
    {σ : St A (Atomic.asig A) X} {vs : Views A} {x : X} {l a b : A} {h : Hist A}

def Can (c : St A (Atomic.asig A) X × Views A) (m : Mem A) (x : X) : Prop :=
  ∃ B V n, RPoolExitsV (Atomic.mach A) c m B x V n

theorem Can.prev {c d : St A (Atomic.asig A) X × Views A}
    (hs : RPoolStep (Atomic.mach A) c m B d n) (next : Can d n x) : Can c m x :=
  let ⟨_, _, _, run⟩ := next
  ⟨_, _, _, .step hs run⟩

private theorem unshare_step (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ V.ts l) :
    ∃ t, ∃ ht : 0 < t, (Atomic.mach A).ActStep ⟨.inr .unshare, (l, V)⟩ m ∅
      (h.lastVal, (V ⊔ h.lastVw).set l t) (wr m l t ht h.lastVal (V ⊔ h.lastVw)) := by
  let t := max h.lastTs ((V ⊔ h.lastVw).ts l) + 1
  have free : h.msg (h.lastTs + 1) = none := by
    by_contra hn
    exact Nat.not_succ_le_self _ (Hist.le_lastTs hn)
  refine ⟨t, Nat.succ_pos _, _, (Atomic.step_unshare ..).trans (Atomic.acc_some e seen), ?_,
    Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  refine ⟨_, _, ⟨_, _, t, Nat.succ_pos _, h.reads_last _, free, ?_, ?_, rfl⟩, rfl⟩
  · exact Nat.lt_succ_of_le (le_max_right _ _)
  · exact Nat.lt_succ_of_le (le_max_left _ _)

private theorem cleanup
    (main : σ.tree Thr.main = some (Tree.node ⟨.inl (.inr .unshare), l⟩ fun w =>
      Tree.node ⟨.inl (.inl Std.SEOpD16.free), l⟩ fun _ => Tree.ret (out w)))
    (empty : σ.thr.dom = ∅) (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ (vs.view Thr.main).ts l) :
    Can (σ, vs) m (out h.lastVal) := by
  obtain ⟨t, ht, un⟩ := unshare_step e seen
  apply Can.prev (.base main un (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _))
  let V := vs.view Thr.main ⊔ h.lastVw
  let m' := wr m l t ht h.lastVal V
  have loc : m'.val l = some ⟨Hist.one t ht (h.lastVal, V.set l t)⟩ := FMap.val_insert_self ..
  have free : (Atomic.mach A).ActStep ⟨.inl Std.SEOpD16.free, (l, V.set l t)⟩ m' ∅
      (PUnit.unit, V.set l t) (m'.erase l) :=
    ⟨_, RAV.step_free loc (by simp), rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  have next := St.tree_setTree_self σ.main_mem_threads (hasSupp_sub (St.hasSupp_tree main) h.lastVal)
  apply Can.prev (.base (𝒱 := vs.setView Thr.main (V.set l t)) next free (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _))
  refine ⟨_, _, _, .done ⟨?_, ?_⟩⟩
  · exact Option.some.inj (St.tree_init_main (S := Atomic.asig A) (Tree.finSupp_ret _))
  · intro a u hu
    have ha : a ∈ σ.thr.dom := FMap.mem_dom_of_eq_some hu
    rw [empty] at ha
    simp at ha

theorem collect_returns (main : σ.tree Thr.main = some (collect out l a b))
    (dom : σ.thr.dom ⊆ {a, b}) (ra : σ.JoinReady a) (rb : σ.JoinReady b) (ne : a ≠ b)
    (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ (vs.view Thr.main).ts l) :
    Can (σ, vs) m (out h.lastVal) := by
  have go := RPoolStep.join (MR := Atomic.mach A) (𝒱 := vs) (m := m) main ra
  apply Can.prev go
  have next := St.tree_setTree_self σ.main_mem_threads (hasSupp_sub (St.hasSupp_tree main) PUnit.unit)
  rw [← St.tree_dropThr_of_ne (a := a) Sum.inr_ne_inl] at next
  apply Can.prev (.join next (by
    obtain ⟨t, et, done⟩ := rb
    exact ⟨t, (FMap.val_erase_of_ne _ ne.symm).trans et, done⟩))
  apply cleanup (e := e)
  · rw [St.tree_dropThr_of_ne Sum.inr_ne_inl]
    exact St.tree_setTree_self (St.main_mem_threads _) (hasSupp_sub (St.hasSupp_tree next) PUnit.unit)
  · rw [St.thr_dom_dropThr, St.thr_dom_setTree, St.thr_dom_dropThr, St.thr_dom_setTree]
    ext k
    simp only [Finset.mem_erase, Finset.notMem_empty, iff_false]
    rintro ⟨nb, na, hk⟩
    simpa [na, nb] using dom hk
  · exact (seen.trans (RA.View.le_sup_left _ _ l)).trans (RA.View.le_sup_left _ _ l)

end SSA.CASWinners.Flip.Proofs
