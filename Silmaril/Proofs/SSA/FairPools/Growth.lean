module

public import Silmaril.SSA.FairPools.Defs

/-!
# Starvation with one new competitor per turn

New counterexample for enabled-only ageing with growing populations in
Neel Krishnaswami's *ssa-v2*, fork plan §4.2.
-/

public section

namespace SSA.FairPools.Proofs

/-- Choose a longest-waiting competitor from indices 0 through n. -/
private def best (age : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => let i := best age n
           if age i < age (n+1) then n+1 else i

private theorem best_spec (age : ℕ → ℕ) (n : ℕ) :
    best age n ≤ n ∧ ∀ i ≤ n, age i ≤ age (best age n) := by
  induction n with
  | zero => simp [best]
  | succ n ih =>
    rw [best]
    dsimp only
    split <;> refine ⟨by omega, fun i hi => ?_⟩ <;>
      rcases hi.eq_or_lt with rfl | hi
    all_goals first | omega | have := ih.2 i (by omega); omega

private def age : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i => if i ≤ n ∧ i ≠ best (age n) n then age n i + 1 else 0

private def winner (n : ℕ) := best (age n) n

/-- Among the k+1 competitors already present at k, one escapes
selection through turn 2k-1 and has aged at least k by 2k. -/
private theorem old (k : ℕ) : k ≤ age (2*k) (winner (2*k)) := by
  let choices := (Finset.range k).image fun j => winner (k+j)
  have small : choices.card ≤ k := by
    exact Finset.card_image_le.trans_eq (Finset.card_range k)
  have hn : ¬ Finset.range (k+1) ⊆ choices := by
    intro h
    have := Finset.card_le_card h
    rw [Finset.card_range] at this
    omega
  obtain ⟨i, hi, hout⟩ := Finset.not_subset.1 hn
  have hi' := Finset.mem_range.1 hi
  have grows (j : ℕ) (hj : j ≤ k) : j ≤ age (k+j) i := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hne : i ≠ winner (k+j) := fun e =>
        hout (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), e.symm⟩)
      rw [← Nat.add_assoc, age, ite_eq_left ⟨by omega, hne⟩]
      exact Nat.succ_le_succ (ih (by omega))
  rw [two_mul]
  exact (grows k le_rfl).trans ((best_spec _ _).2 i (by omega))

private def priorities (n : ℕ) : ℕ → ℤ
  | 0 => -(((n+1)/2 : ℕ) : ℤ)
  | i+1 => -(age n i : ℤ)

private theorem eligible (n i : ℕ) : i ∈ growing n ↔ i < n+2 ∧ (i ≠ 0 ∨ n%2 = 0) := by
  unfold growing
  split <;> simp_all [Finset.mem_erase, and_comm]

theorem starvation :
    ∃ a z, Ageing (fun n => Finset.range (n+2)) growing a z ∧
      Often (fun n => 0 ∈ growing n) ∧ (∀ n, a n ≠ 0) := by
  refine ⟨fun n => winner n + 1, priorities, ⟨?_, ?_⟩, ?_, fun n => by simp⟩
  · intro i _
    cases i <;> simp [priorities, age]
  · intro n
    have hw : winner n ≤ n := (best_spec _ _).1
    refine ⟨fun i hi => Finset.mem_range.2 ((eligible n i).1 hi).1,
      (eligible n (winner n + 1)).2 ⟨by omega, Or.inl (by omega)⟩, ?_, ?_⟩
    · intro i hi
      obtain ⟨hlt, h⟩ := (eligible n i).1 hi
      cases i with
      | zero =>
        have even : n = 2*(n/2) := by omega
        have hmin := old (n/2)
        rw [← even] at hmin
        simp only [priorities]
        omega
      | succ i =>
        have hmin : age n i ≤ age n (winner n) := (best_spec _ _).2 i (by omega)
        simp only [priorities]
        omega
    · intro i hi
      cases i with
      | zero =>
        simp only [Finset.mem_range, eligible, priorities]
        split <;> omega
      | succ i =>
        simp only [Finset.mem_range, eligible, priorities, age, winner]
        split <;> split <;> omega
  · exact fun k => ⟨2*k, by omega, (eligible _ _).2 ⟨by omega, Or.inr (by omega)⟩⟩

end SSA.FairPools.Proofs
