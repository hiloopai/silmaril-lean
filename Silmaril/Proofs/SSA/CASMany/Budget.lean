module

public import Silmaril.Proofs.SSA.CASMany.Conserve

public section
namespace SSA.CASMany.Proofs

theorem twice (n : ℕ) : 2 * triangular n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triangular, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at *
    omega

theorem retries (n : ℕ) : triangular n - n = n * (n - 1) / 2 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Nat.succ_sub_one, Nat.mul_comm (n + 1), ← twice, Nat.mul_div_cancel_left _ (by decide),
      triangular]
    omega

variable {I : Type} [DecidableEq I] {s : Finset I} {b c d : Tally I} {i : I} {sc : Bool} {k : ℕ}

theorem win_cost (v : Valid s b) (hi : i ∈ b.pending) (e : b.value i = b.writes) :
    (b.win i).budget + 1 = b.budget := by
  have more : ∑ a ∈ b.pending.erase i, (b.writes + 1 - b.value a) =
      (∑ a ∈ b.pending.erase i, (b.writes - b.value a)) + (b.pending.erase i).card := by
    calc
      _ = ∑ a ∈ b.pending.erase i, ((b.writes - b.value a) + 1) := Finset.sum_congr rfl (by
        intro a ha
        have bound := v.expect a (Finset.mem_of_mem_erase ha)
        omega)
      _ = _ := by simp [Finset.sum_add_distrib]
  simp only [Tally.budget, Tally.win, more]
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.card_erase_add_one hi, triangular, e]
  omega

theorem miss_cost {j : ℕ} (hi : i ∈ b.pending) (lt : b.value i < j) (le : j ≤ b.writes) :
    (b.miss i j).budget + (j - b.value i) = b.budget := by
  have eq : ∑ a ∈ b.pending.erase i, (b.writes - Function.update b.value i j a) =
      ∑ a ∈ b.pending.erase i, (b.writes - b.value a) :=
    Finset.sum_congr rfl fun _ h => by rw [Function.update_of_ne (Finset.mem_erase.1 h).1]
  simp only [Tally.budget, Tally.miss]
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hi, eq, Function.update_self]
  omega

theorem decreases (v : Valid s b) (tr : Turn sc b i c) : c.budget < b.budget := by
  cases tr with
  | win hi e => have := win_cost v hi e; omega
  | miss j hi lt le _ => have := miss_cost hi lt le; omega

theorem bound (v : Valid s b) (r : Run sc b k d) :
    Valid s d ∧ d.writes ≤ b.writes + k ∧ k + d.budget ≤ b.budget := by
  induction r with
  | nil => exact ⟨v, by omega, by omega⟩
  | step tr _ ih =>
    obtain ⟨hd, hw, hb⟩ := ih (conserve v tr)
    have dec := decreases v tr
    refine ⟨hd, ?_, by omega⟩
    cases tr <;> simp only [Tally.win, Tally.miss] at hw <;> omega

theorem prefix_bound {n : ℕ} (r : Run sc (initial s) n d) :
    Valid s d ∧ d.writes ≤ n ∧ n - d.writes ≤ s.card * (s.card - 1) / 2 := by
  obtain ⟨v, lo, hi⟩ := bound start r
  refine ⟨v, by simpa [initial] using lo, ?_⟩
  have tri (j : ℕ) : j ≤ triangular j := by
    cases j <;> simp [triangular]
  have reserve : d.pending.card ≤ d.budget := (tri _).trans (Nat.le_add_right _ _)
  have limit : n + d.budget ≤ triangular s.card := by simpa [initial, Tally.budget] using hi
  have := v.count
  rw [← retries]
  omega

end SSA.CASMany.Proofs
