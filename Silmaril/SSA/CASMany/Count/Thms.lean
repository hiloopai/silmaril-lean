module

public import Silmaril.SSA.CASMany.Count.Defs
import Silmaril.Proofs.SSA.CASMany.Sharp

public section
namespace SSA.CASMany

theorem triangular_eq (n : ℕ) : triangular n = n * (n + 1) / 2 := by
  rw [← Proofs.twice, Nat.mul_div_cancel_left _ (by decide)]

theorem retries (n : ℕ) : triangular n - n = n * (n - 1) / 2 := Proofs.retries n

variable {I : Type} {s : Finset I}

theorem start : Valid s (initial s) := Proofs.start

variable [DecidableEq I] {b c : Tally I} {i : I} {sc : Bool} {k j : ℕ}

theorem conserve (v : Valid s b) (tr : Turn sc b i c) : Valid s c :=
  Proofs.conserve v tr

theorem win_cost (v : Valid s b) (hi : i ∈ b.pending) (e : b.value i = b.writes) :
    (b.win i).budget + 1 = b.budget :=
  Proofs.win_cost v hi e

theorem miss_cost (hi : i ∈ b.pending) (lt : b.value i < j) (le : j ≤ b.writes) :
    (b.miss i j).budget + (j - b.value i) = b.budget :=
  Proofs.miss_cost hi lt le

theorem decreases (v : Valid s b) (tr : Turn sc b i c) : c.budget < b.budget :=
  Proofs.decreases v tr

theorem bound (v : Valid s b) (r : Run sc b k c) :
    Valid s c ∧ c.writes ≤ b.writes + k ∧ k + c.budget ≤ b.budget :=
  Proofs.bound v r

/-- At every prefix, total comparisons less successful writes counts
all the retries so far. There is room in the budget for every pending success. -/
theorem Run.prefix_bound (r : Run sc (initial s) k c) :
    Valid s c ∧ c.writes ≤ k ∧ k - c.writes ≤ s.card * (s.card - 1) / 2 :=
  Proofs.prefix_bound r

/-- Every assignment of the old values to workers is attainable at the
maximum length, even if mismatches can only use the current value. -/
theorem sharp (sc : Bool) {rank : I → ℕ} (cover : ∀ k < s.card, ∃ i ∈ s, rank i = k) :
    ∃ c, Run sc (initial s) (triangular s.card) c ∧ c.pending = ∅ ∧ ∀ i ∈ s, c.value i = rank i :=
  Proofs.sharp sc cover

theorem place (hi : i ∈ s) (hk : k < s.card) :
    ∃ rank : I → ℕ, rank i = k ∧ ∀ j < s.card, ∃ a ∈ s, rank a = j :=
  Proofs.place hi hk

end SSA.CASMany
