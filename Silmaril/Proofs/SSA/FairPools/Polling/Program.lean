module

public import Silmaril.SSA.FairPools.Polling.Defs
import Silmaril.Proofs.SSA.FairPools.Polling.Samples
import Silmaril.Proofs.SSA.FairPools.Polling.Loop
import Silmaril.Proofs.SSA.FairPools.Polling.Flag
import Silmaril.Proofs.SSA.FairPools.Polling.Publication

/-! After publication, all turns are reads. The two messages remain
unchanged even as the readers' views advance. -/

public section
namespace SSA.FairPools.Polling.Proofs
open Nom RAModelBridge RAModelBridge.Spin FairPools.Spin
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {root a x : A}
  {c d : State A PUnit} {i : Thr A} {B : Finset A} {o : Option (A × ℕ)}
  {b : ℕ} {p : Trace root PUnit} {obs : ℕ → Option ℕ}

private structure Stable (a x : A) (b : ℕ) (c : State A PUnit) : Prop where
  dom : c.thr.dom = {a}
  writer : c.pool.tree (.inl a) = some (background x)
  reader : c.pool.tree Thr.main = some (loop x) ∨ c.pool.tree Thr.main = some (Tree.ret PUnit.unit)
  live : x ∈ c.mem.heap.dom
  clock : c.mem.clock.ts x = b
  log : ∀ r v U, (c.mem.log x).msg r = some (v, U) →
    (r = 0 ∧ v = .num 0) ∨ (r = b ∧ v = .num 1)

private theorem initial (hb : 0 < b) : Stable a x b (afterWrite root a x b) := by
  refine ⟨rfl, St.tree_addThr_self _ _ (background_supported x),
    .inl (St.tree_init_main (supported x)), ?_, ?_, ?_⟩
  · simp [afterWrite, snap, Memory.write, Memory.initial, Heap.set, hb]
  · simp [afterWrite, snap, Memory.write, Memory.initial]
  intro r v U hm
  simp only [afterWrite, snap, Memory.write, Function.update_self, Memory.initial] at hm
  by_cases eq : r = b
  · rw [eq, RA.Hist.add_msg_self] at hm
    exact .inr ⟨eq, (Prod.mk.inj (Option.some.inj hm)).1.symm⟩
  rw [RA.Hist.add_msg_ne _ _ eq] at hm
  by_cases hz : r = 0
  · rw [hz, RA.Hist.add_msg_self] at hm
    exact .inl ⟨hz, by simpa [Heap.single_val] using (Prod.mk.inj (Option.some.inj hm)).1.symm⟩
  rw [RA.Hist.add_msg_ne _ _ hz] at hm
  cases hm

private theorem preserves (hs : Stable a x b c) (h : FairPools.Spin.Tick root c i B d o) :
    Stable a x b d := by
  rcases pair_id hs.dom h with rfl | rfl
  · rcases hs.reader with ht | ht
    · obtain ⟨_, _, r, hr⟩ := observes (ht.trans (congrArg some (unfold_loop x))) h
      obtain ⟨v, _, _, hv⟩ := result ht hr
      have hd : d.pool.tree Thr.main = some (loop x) ∨
          d.pool.tree Thr.main = some (Tree.ret PUnit.unit) := by
        unfold branch at hv
        split at hv
        · exact .inr hv
        · exact .inl hv
      obtain ⟨κ, y, U, _, _, _, _, rfl⟩ := hr
      exact ⟨hs.dom, hs.writer, hd, hs.live, hs.clock, hs.log⟩
    obtain ⟨_, _, hn⟩ := actor (selected h)
    exact (Tree.ret_ne_node _ _ _ (Option.some.inj (ht.symm.trans hn))).elim
  have ht := hs.writer.trans (congrArg some (unfold_background x))
  obtain ⟨_, _, _, κ, v, U, hn, _, _, _, rfl⟩ := observes ht h
  obtain rfl := Tree.node_inj (Option.some.inj (hn.symm.trans ht))
  refine ⟨(St.thr_dom_setTree _ _ _).trans hs.dom,
    St.tree_setTree_self (St.mem_threads.mpr ⟨_, ht⟩) (background_supported x),
    ?_, hs.live, hs.clock, hs.log⟩
  have he := St.tree_setTree_of_ne (σ := c.pool) (show Thr.main ≠ .inl a by intro e; cases e)
    (background x)
  exact hs.reader.imp (he.trans ·) (he.trans ·)

theorem flag_returns (h0 : p.state 0 = startFlag root x) (hf : p.fair .weak)
    (hs : Samples p Thr.main x obs) (hm : Propagates p x obs) :
    ∃ a t b k, root ≠ a ∧ x ≠ a ∧ p.names 0 = {a} ∧ 0 < t ∧ p.pick t = .inl a ∧
      0 < b ∧ p.state (t + 1) = afterWrite root a x b ∧ t < k ∧
      p.pick k = Thr.main ∧ obs k = some b ∧
      (p.state (k + 1)).pool.tree Thr.main = some (Tree.ret PUnit.unit) := by
  obtain ⟨a, t, b, ha, hx, hn, ht, hp, hb, hd⟩ := flag_publishes h0 hf
  have stays (k) (hk : t+1 ≤ k) : Stable a x b (p.state k) := by
    induction k, hk using Nat.le_induction with
    | base => rw [hd]; exact initial hb
    | succ k _ ih => exact preserves ih (p.tick k)
  have ho : Signalled p x := by
    refine ⟨b, t+1, fun k hk => ?_⟩
    have he := stays k hk
    refine ⟨he.live, he.clock.ge, fun r v U hr hv => ?_⟩
    rcases he.log r v U hv with ⟨rfl, _⟩ | ⟨_, heq⟩
    · omega
    · exact heq
  have hw : (p.state 0).mem.WF := by rw [h0]; exact initial_wf _
  have hu : (p.state (t + 1)).pool.tree Thr.main = some (loop x) := by
    rw [hd]
    exact St.tree_init_main (supported x)
  obtain ⟨k, r, U, hk, hi, hr, hv, he⟩ := returns hu hw hf hs hm ho
  rcases (stays k hk).log _ _ _ hv with ⟨_, err⟩ | ⟨eq, _⟩
  · cases err
  exact ⟨a, t, b, k, ha, hx, hn, ht, hp, hb, hd, hk, hi, hr.trans (congrArg some eq), he⟩

end
end SSA.FairPools.Polling.Proofs
