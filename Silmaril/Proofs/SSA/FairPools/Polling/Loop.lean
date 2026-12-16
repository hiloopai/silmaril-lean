module

public import Silmaril.SSA.FairPools.Polling.Defs
import Silmaril.Proofs.SSA.FairPools.Polling.Samples

/-! Thread and data fairness force a stable signal to be observed. -/

public section
namespace SSA.FairPools.Polling.Proofs
open Nom RAModelBridge RAModelBridge.Spin FairPools.Spin
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {root x : A}
  {c d : State A X} {i j : Thr A} {B : Finset A} {o : Option (A × ℕ)}
  {p : Trace root PUnit} {obs : ℕ → Option ℕ}

open Classical in
abbrev branch (x : A) (v : Val A) := if v = Val.num 1 then Tree.ret PUnit.unit else loop x

theorem unfold_loop (x : A) : loop x = Tree.node (load x) (branch x) := by
  unfold loop
  erw [Tree.dagger_fix, Tree.bind_node]
  congr 1
  funext v
  rw [Tree.ret_bind]
  change Val A at v
  by_cases h : v = .num 1 <;> simp [branch, h, loop]

theorem supported (x : A) : HasSupp (loop x) := by
  refine ⟨{x}, fun π hπ => ?_⟩
  have he : π • x = x := hπ x (Finset.mem_singleton_self _)
  unfold loop
  apply Tree.smul_dagger
  intro _
  erw [Tree.smul_node]
  change Tree.node (R := (thrSig A (RAModelBridge.Sig A)).R) (load (π • x)) (fun v : Val A =>
    π • Tree.ret (if π⁻¹ • v = .num 1 then Sum.inl PUnit.unit else Sum.inr PUnit.unit)) = _
  erw [he]
  congr 1
  funext v
  change Val A at v
  erw [Tree.smul_ret]
  cases v <;> simp [Val.smul_name, Val.smul_num]

/-- A nonterminal thread's tree is preserved by another thread's turn. -/
private theorem persists {u} (h : FairPools.Spin.Tick root c j B d o)
    (ht : c.pool.tree i = some u) (hn : ¬ Ended u) (he : i ≠ j) : d.pool.tree i = some u := by
  cases o with
  | some v => rwa [h.2.1]
  | none =>
    obtain ⟨_, _, _, _, h, _, rfl⟩ := h
    cases h with
    | base | newlock | acquire | release | destroy => exact (St.tree_setTree_of_ne he _).trans ht
    | detach => exact ((St.tree_detach _ _ _).trans (St.tree_setTree_of_ne he _)).trans ht
    | @fork κ a _ hf _ =>
      have hi : i ≠ Sum.inl a := fun eq =>
        hf (St.thr_dom_subset (supp_supports c.pool) (St.inl_mem_threads.mp
          (eq ▸ St.mem_threads.mpr ⟨u, ht⟩)))
      exact ((St.tree_addThr_of_ne hi _).trans (St.tree_setTree_of_ne he _)).trans ht
    | @join a κ _ hr =>
      have hi : i ≠ Sum.inl a := by
        intro eq
        obtain ⟨_, hv, he⟩ := (St.joinReady_iff.mp hr).2
        rw [← eq, ht] at hv
        exact hn ((Option.some.inj hv).symm ▸ he)
      exact ((St.tree_dropThr_of_ne hi).trans (St.tree_setTree_of_ne he _)).trans ht

theorem result {c d : State A PUnit} {k : ℕ}
    (ht : c.pool.tree i = some (loop x)) (h : Sample root c i x k d) :
    ∃ v U, (c.mem.log x).msg k = some (v, U) ∧ d.pool.tree i = some (branch x v) := by
  obtain ⟨κ, b, U, hu, _, _, hv, rfl⟩ := h
  rw [unfold_loop] at ht
  obtain rfl := Tree.node_inj (Option.some.inj (hu.symm.trans ht))
  refine ⟨b, U, hv, St.tree_setTree_self (St.mem_threads.mpr ⟨_, ht⟩) ?_⟩
  unfold branch
  split
  · exact ⟨∅, Tree.supports_ret_iff.mpr fun _ _ => rfl⟩
  · exact supported x

theorem returns {n : ℕ} (ht : (p.state n).pool.tree i = some (loop x))
    (hw : (p.state 0).mem.WF) (hf : p.fair .weak) (hs : Samples p i x obs)
    (hm : Propagates p x obs) (ho : Signalled p x) :
    ∃ k r U, n ≤ k ∧ p.pick k = i ∧ obs k = some r ∧
      ((p.state k).mem.log x).msg r = some (.num 1, U) ∧
      (p.state (k + 1)).pool.tree i = some (Tree.ret PUnit.unit) := by
  by_contra h
  have loses (k : ℕ) (hk : n ≤ k) (hl : (p.state k).pool.tree i = some (loop x))
      (hi : p.pick k = i) : (p.state (k + 1)).pool.tree i = some (loop x) ∧
        ∃ r v U, obs k = some r ∧ ((p.state k).mem.log x).msg r = some (v, U) ∧ v ≠ .num 1 := by
    have hx := hs k
    cases e : obs k with
    | none =>
      rw [e] at hx
      exact (hx ⟨hi, _, hl.trans (congrArg some (unfold_loop x))⟩).elim
    | some r =>
      rw [e] at hx
      obtain ⟨v, U, ht, hr⟩ := result hl hx.2
      by_cases eq : v = .num 1
      · subst v
        exact (h ⟨k, r, U, hk, hi, e, ht, by simpa [branch] using hr⟩).elim
      exact ⟨by simpa [branch, eq] using hr, r, v, U, rfl, ht, eq⟩
  have stays (k : ℕ) (hk : n ≤ k) : (p.state k).pool.tree i = some (loop x) := by
    induction k, hk using Nat.le_induction with
    | base => exact ht
    | succ k hk ih =>
      by_cases hi : p.pick k = i
      · exact (loses k hk ih hi).1
      refine persists (p.tick k) ih ?_ (Ne.symm hi)
      rw [unfold_loop]
      exact not_ended_node (by intro h; cases h)
  obtain ⟨b, t, hb⟩ := ho
  obtain ⟨u, hu⟩ := hm b ⟨t, fun k hk => ⟨(hb k hk).1, (hb k hk).2.1⟩⟩
  obtain ⟨k, hk, hi⟩ := hf i (max n (max t u)) (fun k hk => by
    have hl := stays k (by omega)
    rw [unfold_loop] at hl
    obtain ⟨d, hd⟩ := current (root := root) hl (wf p hw k) (hb k (by omega)).1
    exact .inl ⟨∅, d, takes hd⟩)
  obtain ⟨_, r, v, U, he, hm, ne⟩ := loses k (by omega) (stays k (by omega)) hi
  exact ne ((hb k (by omega)).2.2 r v U (hu k r (by omega) he) hm)

end
end SSA.FairPools.Polling.Proofs
