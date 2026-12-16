module

public import Silmaril.SSA.FairPools.Polling.Defs

/-! Recording and erasing actual release/acquire reads. -/

public section
namespace SSA.FairPools.Polling.Proofs
open Nom RAModelBridge RAModelBridge.Spin FairPools.Spin
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {root x : A}
  {c d : State A X} {i : Thr A} {B : Finset A} {o : Option (A × ℕ)}

theorem actor (h : Eligible root c i) : ∃ l κ, c.pool.tree i = some (Tree.node l κ) := by
  rcases h with ⟨_, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, ht, _⟩
  · cases h <;> exact ⟨_, _, by assumption⟩
  · exact ⟨_, _, ht⟩

theorem takes {r : ℕ} (h : Sample root c i x r d) : Takes root c i ∅ d := by
  obtain ⟨κ, b, U, ht, hx, hv, hm, rfl⟩ := h
  exact ⟨_, _, _, _, .base ht (.read hx hv hm) (Finset.disjoint_empty_left _),
    Finset.disjoint_empty_left _, by rw [Finset.union_empty]⟩

theorem observes {κ} (ht : c.pool.tree i = some (Tree.node (load x) κ))
    (hs : FairPools.Spin.Tick root c i B d o) : B = ∅ ∧ o = none ∧ ∃ r, Sample root c i x r d := by
  cases o with
  | some v =>
    obtain ⟨_, _, _, _, _, hn, _⟩ := hs
    cases (ActSig.Act.mk.inj (Tree.node_act_inj (Option.some.inj (ht.symm.trans hn)))).1
  | none =>
    obtain ⟨_, _, _, _, hi, _, rfl⟩ := hs
    cases hi with
    | fork hn _ _ | join hn _ | detach hn _ | newlock hn _ _ | acquire hn _ _ | release hn _ _ | destroy hn _ _ =>
      cases (ActSig.Act.mk.inj (Tree.node_act_inj (Option.some.inj (ht.symm.trans hn)))).1
    | base hn ha _ =>
      have eq := Tree.node_act_inj (Option.some.inj (ht.symm.trans hn))
      obtain rfl := Sum.inl.inj (ActSig.Act.mk.inj eq).1
      obtain rfl := eq_of_heq (ActSig.Act.mk.inj eq).2
      cases ha with
      | read hx hv hm => exact ⟨rfl, rfl, _, _, _, _, hn, hx, hv, hm, by rw [Finset.union_empty]⟩

theorem samples (p : Trace root X) (i : Thr A) (x : A) : ∃ f, Samples p i x f := by
  have each (k : ℕ) : ∃ o : Option ℕ, match o with
      | none => ¬ (p.pick k = i ∧ ∃ κ, (p.state k).pool.tree i = some (Tree.node (load x) κ))
      | some r => p.pick k = i ∧ Sample root (p.state k) i x r (p.state (k + 1)) := by
    by_cases h : p.pick k = i ∧ ∃ κ, (p.state k).pool.tree i = some (Tree.node (load x) κ)
    · obtain ⟨he, _, ht⟩ := h
      obtain ⟨_, _, r, hr⟩ := observes ht (he ▸ p.tick k)
      exact ⟨some r, he, hr⟩
    exact ⟨none, h⟩
  choose f hf using each
  exact ⟨f, hf⟩

theorem current {κ} (ht : c.pool.tree i = some (Tree.node (load x) κ))
    (hw : c.mem.WF) (hx : x ∈ c.mem.heap.dom) : ∃ d, Sample root c i x (c.mem.clock.ts x) d := by
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp ((c.mem.heap.hdom x).mp hx)
  obtain ⟨U, hu⟩ := hw.value x b hb
  exact ⟨_, κ, b, U, ht, hx, fits_le hw (hw.owner _) _, hu, rfl⟩

theorem wf (p : Trace root X) (h : (p.state 0).mem.WF) (k : ℕ) : (p.state k).mem.WF := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have hs := step_iff.mpr ⟨p.pick k, p.miss k, p.tick k⟩
    exact run_wf ih (run_project (.step hs (.refl _)))

end
end SSA.FairPools.Polling.Proofs
