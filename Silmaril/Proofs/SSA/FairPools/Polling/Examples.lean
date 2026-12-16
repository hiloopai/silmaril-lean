module

public import Silmaril.SSA.FairPools.Polling.Defs
import Silmaril.Proofs.SSA.FairPools.Polling.Samples
import Silmaril.Proofs.SSA.FairPools.Polling.Loop
import Silmaril.Proofs.SSA.FairPools.Polling.Steps

/-! Infinite executions of the same program after the same write. -/

public section
namespace SSA.FairPools.Polling.Proofs
open Nom RAModelBridge RAModelBridge.Spin FairPools.Spin
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {root a x : A} {p : Trace root PUnit}

private theorem signalled (h : root ≠ a) (hs : ∀ k, ∃ b, p.state k = post root a x b) :
    Signalled p x := by
  refine ⟨1, 0, fun k _ => ?_⟩
  obtain ⟨b, hb⟩ := hs k
  rw [hb, clock b]
  exact ⟨live b, le_rfl, fun _ _ _ hr hm => post_signal h b hr hm⟩

private def alternating (x : A) (h : root ≠ a) : Trace root PUnit where
  state _ := post root a x false
  pick k := if k % 2 = 0 then Thr.main else .inl a
  names _ := ∅
  miss _ := none
  tick k := by
    split
    · exact takes (old h)
    · exact takes (child h false)

theorem stale_forever (h : root ≠ a) :
    ∃ p : Trace root PUnit, (∀ k, p.state k = afterWrite root a x 1) ∧
      p.fair .strong ∧ p.latest ∧ Signalled p x ∧
      (∀ k, p.pick (2 * k) = Thr.main ∧ p.pick (2 * k + 1) = .inl a) ∧
      ∀ f, Samples p Thr.main x f → ¬ Propagates p x f := by
  let p := alternating x h
  have ho : Signalled p x := signalled h (fun _ => ⟨false, rfl⟩)
  have hp (k : ℕ) : p.pick (2 * k) = Thr.main ∧ p.pick (2 * k + 1) = .inl a := by
    simp [p, alternating]
  have hf : p.fair .strong := by
    intro i he k
    obtain ⟨_, _, hi⟩ := he k
    rcases eligible hi with rfl | ⟨rfl, _⟩
    · exact ⟨2*k+1, by omega, (hp k).2⟩
    · exact ⟨2*k, by omega, (hp k).1⟩
  refine ⟨p, fun _ => start_post, hf, fun _ _ _ _ e _ => (nomatch e), ho, hp, fun f hs hm => ?_⟩
  obtain ⟨k, _, _, _, _, _, _, ht⟩ :=
    returns (n := 0) pending (alternatives h).1 (Strong.weak hf) hs hm ho
  have hn : (p.state (k + 1)).pool.tree Thr.main = some (loop x) := pending
  rw [unfold_loop] at hn
  exact Tree.ret_ne_node _ _ _ (Option.some.inj (ht.symm.trans hn))

private def alone (x : A) (h : root ≠ a) : Trace root PUnit :=
  ⟨fun _ => post root a x false, fun _ => .inl a, fun _ => ∅, fun _ => none,
    fun _ => takes (child h false)⟩

theorem starved_reader (h : root ≠ a) :
    ∃ p : Trace root PUnit, (∀ k, p.state k = afterWrite root a x 1 ∧ p.pick k = .inl a) ∧
      ¬ p.fair .weak ∧ Signalled p x ∧
      Samples p (.inl a) x (fun _ => some 1) ∧ Latest p x (fun _ => some 1) ∧
      Samples p Thr.main x (fun _ => none) ∧ Latest p x (fun _ => none) := by
  let p := alone x h
  have hn : ¬ p.fair .weak := by
    intro hf
    obtain ⟨_, _, he⟩ := hf Thr.main 0 (fun _ _ => .inl ⟨_, _, takes (old h)⟩)
    cases he
  refine ⟨p, fun _ => ⟨start_post, rfl⟩, hn, signalled h (fun _ => ⟨false, rfl⟩),
    fun _ => ⟨rfl, child h false⟩, ?_, fun _ he => (nomatch he.1), fun _ _ he => nomatch he⟩
  intro k r he
  exact (Option.some.inj he).symm.trans (clock false).symm

private def delayed (x : A) (h : root ≠ a) (n : ℕ) : Trace root PUnit where
  state k := if k ≤ n then post root a x false else post root a x true
  pick k := if k ≤ n then Thr.main else .inl a
  names _ := ∅
  miss _ := none
  tick k := by
    by_cases before : k + 1 ≤ n
    · simp only [ite_eq_left before, ite_eq_left (show k ≤ n by omega)]
      exact takes (old h)
    by_cases now : k ≤ n
    · simp only [ite_eq_left now, ite_eq_right before]
      exact takes (new h)
    simp only [ite_eq_right now, ite_eq_right before]
    exact takes (child h true)

theorem arbitrary_delay (h : root ≠ a) (n : ℕ) :
    ∃ (p : Trace root PUnit) (f : ℕ → Option ℕ),
      p.fair .strong ∧ Signalled p x ∧ Samples p Thr.main x f ∧ Propagates p x f ∧
      (∀ k, k ≤ n → p.state k = afterWrite root a x 1 ∧ p.pick k = Thr.main) ∧
      (∀ k, k < n → f k = some 0) ∧ f n = some 1 ∧
      (∀ k, n < k → (p.state k).pool.tree Thr.main = some (Tree.ret PUnit.unit) ∧
        p.pick k = .inl a ∧ Sample root (p.state k) (.inl a) x 1 (p.state (k + 1))) := by
  let p := delayed x h n
  let f k := if k < n then some 0 else if k = n then some 1 else none
  have before (k) (hk : k ≤ n) : p.state k = post root a x false ∧ p.pick k = Thr.main :=
    ⟨ite_eq_left hk, ite_eq_left hk⟩
  have after (k) (hk : n < k) : p.state k = post root a x true ∧ p.pick k = .inl a :=
    ⟨ite_eq_right hk.not_ge, ite_eq_right hk.not_ge⟩
  have hf : p.fair .strong := by
    intro i hi k
    obtain ⟨t, ht, he⟩ := hi (max k (n + 1))
    obtain ⟨hd, hp⟩ := after t (by omega)
    change Eligible root (p.state t) i at he
    rw [hd] at he
    rcases eligible he with rfl | ⟨_, eq⟩
    · exact ⟨t, by omega, hp⟩
    cases eq
  have ho : Signalled p x := signalled h (fun k => by
    by_cases hk : k ≤ n
    · exact ⟨false, (before k hk).1⟩
    exact ⟨true, (after k (by omega)).1⟩)
  have last : f n = some 1 := by simp [f]
  have stop (k) (hk : n < k) : f k = none := by simp [f, hk.not_gt, hk.ne']
  have hs : Samples p Thr.main x f := by
    intro k
    rcases lt_trichotomy k n with hk | rfl | hk
    · rw [show f k = some 0 from ite_eq_left hk, (before k hk.le).1, (before (k + 1) hk).1]
      exact ⟨(before k hk.le).2, old h⟩
    · rw [last, (before k le_rfl).1, (after (k + 1) (by omega)).1]
      exact ⟨(before k le_rfl).2, new h⟩
    · rw [stop k hk, (after k hk).2]
      exact fun he => nomatch he.1
  have hm : Propagates p x f := by
    intro _ _
    refine ⟨n+1, fun k _ hk he => ?_⟩
    rw [stop k hk] at he
    cases he
  refine ⟨p, f, hf, ho, hs, hm, fun k hk => ⟨(before k hk).1.trans start_post, (before k hk).2⟩,
    fun _ hk => ite_eq_left hk, last, fun k hk => ?_⟩
  rw [(after k hk).1, (after (k + 1) (by omega)).1]
  exact ⟨finished, (after k hk).2, child h true⟩

end
end SSA.FairPools.Polling.Proofs
