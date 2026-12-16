module

public import Silmaril.SSA.FairPools.Polling.Defs
import Silmaril.Proofs.SSA.FairPools.Polling.Samples
import Silmaril.Proofs.SSA.FairPools.Polling.Flag
import Silmaril.Proofs.SSA.FairPools.Polling.Examples

/-! Realize both fairness premises from the initial pool, with any finite delay. -/

public section
namespace SSA.FairPools.Polling.Proofs
open Nom RAModelBridge RAModelBridge.Spin FairPools.Spin
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {root x : A}
  {c : State A X} {i j : Thr A} {B : Finset A} {p : Trace root X} {f : ℕ → Option ℕ}

private def cons {α} (a : α) (s : ℕ → α) : ℕ → α
  | 0 => a
  | k+1 => s k

private def prepend (h : Takes root c i B (p.state 0)) : Trace root X where
  state := cons c p.state
  pick := cons i p.pick
  names := cons B p.names
  miss := cons none p.miss
  tick
    | 0 => h
    | k+1 => p.tick k

private theorem extend (h : Takes root c i B (p.state 0)) (hf : p.fair .strong)
    (hs : Samples p j x f) (hm : Propagates p x f) :
    ∃ (q : Trace root X) (g : ℕ → Option ℕ), q.state 0 = c ∧ q.fair .strong ∧
      Samples q j x g ∧ Propagates q x g ∧ ∀ k, q.state (k + 1) = p.state k ∧ g (k + 1) = f k := by
  let q := prepend h
  obtain ⟨f', hf'⟩ := samples q j x
  refine ⟨q, cons (f' 0) f, rfl, ?_, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
  · intro a ha n
    have he : Often (fun k => Eligible root (p.state k) a) := by
      intro k
      obtain ⟨_ | u, hu, he⟩ := ha (k + 1)
      · omega
      exact ⟨u, by omega, he⟩
    obtain ⟨k, hk, hp⟩ := hf a he n
    exact ⟨k+1, by omega, hp⟩
  · rintro (_ | k)
    · exact hf' 0
    · exact hs k
  rintro b ⟨t, ht⟩
  obtain ⟨u, hu⟩ := hm b ⟨t, fun k hk => ht (k + 1) (by omega)⟩
  refine ⟨u+1, ?_⟩
  rintro (_ | k) r hk he
  · omega
  exact hu k r (by omega) he

theorem flag_delay (root x : A) (n : ℕ) :
    ∃ (p : Trace root PUnit) (f : ℕ → Option ℕ), p.state 0 = startFlag root x ∧
      p.fair .strong ∧ Samples p Thr.main x f ∧ Propagates p x f ∧
      (∀ k, k < n → f (k + 2) = some 0) ∧ f (n + 2) = some 1 ∧
      (p.state (n + 3)).pool.tree Thr.main = some (Tree.ret PUnit.unit) := by
  obtain ⟨a, d, ha, _, hi, hw⟩ := fork_write root x
  obtain ⟨p, f, hf, _, hs, hm, he, hb, hl, hd⟩ := arbitrary_delay (x := x) ha n
  rw [← (he 0 (Nat.zero_le n)).1] at hw
  obtain ⟨q, g, hq, hqf, hqs, hqm, hqp⟩ := extend hw hf hs hm
  rw [← hq] at hi
  obtain ⟨r, u, hr, hrf, hrs, hrm, hrq⟩ := extend hi hqf hqs hqm
  have obs (k) : u (k + 2) = f k := (hrq (k + 1)).2.trans (hqp k).2
  have state : r.state (n + 3) = p.state (n + 1) := (hrq (n + 2)).1.trans (hqp (n + 1)).1
  exact ⟨r, u, hr, hrf, hrs, hrm, fun k hk => (obs k).trans (hb k hk),
    (obs n).trans hl, state.symm ▸ (hd (n + 1) (by omega)).1⟩

end
end SSA.FairPools.Polling.Proofs
