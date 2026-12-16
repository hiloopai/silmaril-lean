module

public import Silmaril.SSA.FairPools.Polling.Defs
import Silmaril.Proofs.SSA.FairPools.Polling.Samples
import Silmaril.Proofs.SSA.FairPools.Polling.Loop
import Silmaril.Proofs.SSA.FairPools.Polling.Flag

/-! Weak scheduling forces the fresh child to write. Before it does,
every possible parent read leaves the exact post-fork state unchanged. -/

public section
namespace SSA.FairPools.Polling.Proofs
open Nom RAModelBridge RAModelBridge.Spin FairPools.Spin
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {root a x : A}
  {c d : State A PUnit} {i : Thr A} {B : Finset A} {o : Option (A × ℕ)}
  {p : Trace root PUnit}

theorem selected (h : FairPools.Spin.Tick root c i B d o) : Eligible root c i := by
  cases o with
  | some _ => exact .inr ⟨_, _, h.2.2⟩
  | none => exact .inl ⟨B, d, h⟩

private theorem first (h : FairPools.Spin.Tick root (startFlag root x) i B d o) :
    ∃ a, root ≠ a ∧ x ≠ a ∧ B = {a} ∧ d = queued root a x := by
  have hi : i = Thr.main := by
    obtain ⟨_, _, ht⟩ := actor (selected h)
    cases i with
    | inr u => cases u; rfl
    | inl y =>
      have hc := St.inl_mem_threads.mp (St.mem_threads.mpr ⟨_, ht⟩)
      exact (Finset.notMem_empty y hc).elim
  subst i
  let c := startFlag root x
  have ht : c.pool.tree Thr.main = some (flag x) := St.tree_init_main (flag_supported x)
  cases o with
  | some v =>
    obtain ⟨_, _, _, _, _, hn, _⟩ := h
    cases (ActSig.Act.mk.inj (Tree.node_act_inj (Option.some.inj (ht.symm.trans hn)))).1
  | none =>
    obtain ⟨_, _, _, _, hi, hd, rfl⟩ := h
    cases hi with
    | base hn _ _ | join hn _ | detach hn _ | newlock hn _ _ | acquire hn _ _ | release hn _ _ | destroy hn _ _ =>
      cases (ActSig.Act.mk.inj (Tree.node_act_inj (Option.some.inj (ht.symm.trans hn)))).1
    | @fork κ a hn _ _ =>
      obtain rfl := Tree.node_inj (Option.some.inj (hn.symm.trans ht))
      have hk : a ≠ root ∧ a ≠ x := by
        simpa [startFlag, snap] using Finset.disjoint_singleton_left.mp hd
      refine ⟨a, hk.1.symm, hk.2.symm, rfl, ?_⟩
      have he : c.mem.publish root (.inl a) = c.mem := reinstall c.mem (.inl a)
      change snap _ _ (c.mem.publish root (.inl a)) _ = _
      rw [he]
      rfl

theorem pair_id (hc : c.thr.dom = {a}) (h : FairPools.Spin.Tick root c i B d o) :
    i = Thr.main ∨ i = .inl a := by
  obtain ⟨_, _, ht⟩ := actor (selected h)
  cases i with
  | inr u => cases u; exact .inl rfl
  | inl y =>
    have hy : y ∈ c.thr.dom := St.inl_mem_threads.mp (St.mem_threads.mpr ⟨_, ht⟩)
    rw [hc] at hy
    exact .inr (congrArg Sum.inl (Finset.mem_singleton.mp hy))

private theorem no_change (h : FairPools.Spin.Tick root (queued root a x) Thr.main B d o) :
    d = queued root a x := by
  let c := queued root a x
  have ht : c.pool.tree Thr.main = some (loop x) := St.tree_init_main (supported x)
  rw [unfold_loop] at ht
  obtain ⟨_, _, r, κ, v, U, hn, _, _, hm, rfl⟩ := observes ht h
  obtain rfl := Tree.node_inj (Option.some.inj (hn.symm.trans ht))
  have hw : c.mem.WF := initial_wf _
  have hr := (hw.last x).2 r (by rw [hm]; exact Option.some_ne_none _)
  change r ≤ 0 at hr
  obtain rfl := Nat.eq_zero_of_le_zero hr
  have he : (c.mem.log x).msg 0 = some (Val.num 0, RA.View.zero) := by
    simp [c, snap, Memory.initial, Heap.single_val]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hm.symm.trans he))
  have hv : c.mem.install (.inl root) (c.mem.view (.inl root) ⊔ .zero) = c.mem :=
    reinstall c.mem (.inl root)
  change snap (c.pool.setTree Thr.main (branch x (.num 0))) c.words
    (c.mem.install (.inl root) (c.mem.view (.inl root) ⊔ .zero)) c.known = c
  rw [hv, show branch x (.num 0) = loop x by simp [branch]]
  rfl

private theorem writes (h : FairPools.Spin.Tick root (queued root a x) (.inl a) B d o) :
    ∃ b, 0 < b ∧ d = afterWrite root a x b := by
  have ht : (queued root a x).pool.tree (.inl a) = some (publish x) :=
    St.tree_addThr_self _ a (publish_supported x)
  cases o with
  | some v =>
    obtain ⟨_, _, _, _, _, hn, _⟩ := h
    cases (ActSig.Act.mk.inj (Tree.node_act_inj (Option.some.inj (ht.symm.trans hn)))).1
  | none =>
    obtain ⟨_, _, _, _, hi, _, rfl⟩ := h
    cases hi with
    | fork hn _ _ | join hn _ | detach hn _ | newlock hn _ _ | acquire hn _ _ | release hn _ _ | destroy hn _ _ =>
      cases (ActSig.Act.mk.inj (Tree.node_act_inj (Option.some.inj (ht.symm.trans hn)))).1
    | base hn ha _ =>
      have eq := Tree.node_act_inj (Option.some.inj (ht.symm.trans hn))
      obtain rfl := Sum.inl.inj (ActSig.Act.mk.inj eq).1
      obtain rfl := eq_of_heq (ActSig.Act.mk.inj eq).2
      obtain rfl := Tree.node_inj (Option.some.inj (hn.symm.trans ht))
      cases ha with
      | write _ hv _ =>
        refine ⟨_, hv, ?_⟩
        rw [Finset.union_empty]
        change snap (((St.init (loop x)).addThr a (publish x)).setTree (.inl a) (background x))
          _ _ _ = _
        rw [replace_child]
        rfl

theorem flag_publishes (h0 : p.state 0 = startFlag root x) (hf : p.fair .weak) :
    ∃ a t b, root ≠ a ∧ x ≠ a ∧ p.names 0 = {a} ∧ 0 < t ∧ p.pick t = .inl a ∧
      0 < b ∧ p.state (t + 1) = afterWrite root a x b := by
  have hi := p.tick 0
  rw [h0] at hi
  obtain ⟨a, ha, hx, hn, hs⟩ := first hi
  by_contra hh
  have remains (k) (hk : 1 ≤ k) : p.state k = queued root a x := by
    induction k, hk using Nat.le_induction with
    | base => exact hs
    | succ k hk ih =>
      have h := p.tick k
      rw [ih] at h
      rcases pair_id (a := a) rfl h with he | he
      · exact no_change (he ▸ h)
      obtain ⟨b, hb, hd⟩ := writes (he ▸ h)
      exact (hh ⟨a, k, b, ha, hx, hn, hk, he, hb, hd⟩).elim
  obtain ⟨k, hk, he⟩ := hf (.inl a) 1 (fun k hk => by
    change Eligible root (p.state k) (.inl a)
    rw [remains k hk]
    exact .inl ⟨_, _, writer_ready ha⟩)
  have h := p.tick k
  rw [he, remains k hk] at h
  obtain ⟨b, hb, hd⟩ := writes h
  exact hh ⟨a, k, b, ha, hx, hn, hk, he, hb, hd⟩

end
end SSA.FairPools.Polling.Proofs
