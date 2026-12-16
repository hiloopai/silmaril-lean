module

public import Silmaril.SSA.FairPools.Defs

/-!
# Discharging a transferable waiting obligation

A new trace rule for Neel Krishnaswami's *ssa-v2*, fork plan §4.2.
-/

public section
namespace SSA.FairPools.Proofs

variable {ι : Type*} {E : ℕ → ι → Prop} {a owner : ℕ → ι}
  {pending : ℕ → Prop} {rank : ℕ → ℕ}

/-- A perpetually pending obligation stabilizes at an unserved owner. -/
private theorem unserved (h : Obligation pending owner a rank) {t : ℕ}
    (hp : ∀ k, t ≤ k → pending k) : ∃ n, t ≤ n ∧ ∀ k, n ≤ k → owner k = owner n ∧ a k ≠ owner n := by
  classical
  have hex : ∃ r, ∃ k, t ≤ k ∧ rank k = r := ⟨_, t, le_rfl, rfl⟩
  obtain ⟨n, hn, e⟩ := Nat.find_spec hex
  have low (k : ℕ) (hk : n ≤ k) : rank n ≤ rank k :=
    e.le.trans (Nat.find_min' hex ⟨k, hn.trans hk, rfl⟩)
  have stable (k : ℕ) (hk : n ≤ k) : rank k = rank n ∧ owner k = owner n := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ k hk ih =>
      obtain ⟨hle, hl⟩ := h k (hp k (by omega)) (hp (k+1) (by omega))
      have same : rank (k+1) = rank n := le_antisymm (hle.trans_eq ih.1) (low _ (by omega))
      refine ⟨same, ?_⟩
      by_contra hd
      have := hl (Or.inl (fun eq => hd (eq.trans ih.2)))
      omega
  refine ⟨n, hn, fun k hk => ⟨(stable k hk).2, fun eq => ?_⟩⟩
  have hj := (h k (hp k (by omega)) (hp (k+1) (by omega))).2 (Or.inr (eq.trans (stable k hk).2.symm))
  have := (stable k hk).1
  have := low (k+1) (by omega)
  omega

theorem weak_discharge (hf : Weak E a) (h : Obligation pending owner a rank)
    (he : ∀ k, pending k → E k (owner k)) (t : ℕ) : ∃ k, t ≤ k ∧ ¬ pending k := by
  by_contra! hp
  obtain ⟨n, hn, hold⟩ := unserved h hp
  obtain ⟨k, hk, e⟩ := hf (owner n) n (fun k hk => (hold k hk).1 ▸ he k (hp k (hn.trans hk)))
  exact (hold k hk).2 e

theorem strong_discharge (hf : Strong E a) (h : Obligation pending owner a rank)
    (he : Often fun k => pending k → E k (owner k)) (t : ℕ) : ∃ k, t ≤ k ∧ ¬ pending k := by
  by_contra! hp
  obtain ⟨n, hn, hold⟩ := unserved h hp
  have hen : Often (fun k => E k (owner n)) := by
    intro s
    obtain ⟨k, hk, he⟩ := he (max n s)
    exact ⟨k, by omega, (hold k (by omega)).1 ▸ he (hp k (by omega))⟩
  obtain ⟨k, hk, e⟩ := hf _ hen n
  exact (hold k hk).2 e

end SSA.FairPools.Proofs
