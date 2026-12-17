module

public import Silmaril.SSA.Refinement.RunUniformity.Counter.Defs
public import Silmaril.SSA.Refinement.RunUniformity.Budget.Thms

/-!
# Unbounded delay without unbounded branching

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Sys.MarkBudget

namespace Proofs

private theorem spend (n : ℕ) : Can counter n (.inr n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .more ⟨rfl, rfl⟩ ih

private theorem earn (n k : ℕ) : Can counter (k + n + 1) (.inl k) := by
  induction n generalizing k with
  | zero => exact .more ⟨rfl, rfl⟩ (spend k)
  | succ n ih =>
    rw [show k + (n + 1) = k + 1 + n by omega]
    exact .pre (.inl rfl) (ih (k + 1))

private theorem spent {s n} (h : Can counter n s) : ∀ k, s = .inr k → n ≤ k := by
  induction h with
  | zero => exact fun _ _ => Nat.zero_le _
  | pre a _ ih =>
    rintro k rfl
    rcases a with a | ⟨_, _, m⟩
    · cases a
    cases k with
    | zero => cases m
    | succ k => exact (ih k m).trans (Nat.le_succ k)
  | more m _ ih =>
    rintro k rfl
    cases k with
    | zero => cases m.2
    | succ k => exact Nat.succ_le_succ (ih k m.2)

theorem counter_reps (s : ℕ ⊕ ℕ) :
    FiniteReps counter (counter.tr s) ∧ FiniteReps counter (counter.move s true) := by
  let F : Finset (ℕ ⊕ ℕ) := match s with
    | .inl k => {.inl (k + 1), .inr k}
    | .inr k => {.inr (k - 1)}
  have covered : ∀ t, counter.tr s t → t ∈ F := by
    rintro t (a | ⟨b, m⟩)
    · cases s with
      | inl k => exact Finset.mem_insert.mpr (.inl a)
      | inr k => cases a
    · rcases s with k | (_ | k)
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr m.2))
      · cases m.2
      · exact Finset.mem_singleton.mpr m.2
  have sim : counter.Sim counter Eq :=
    ⟨fun _ _ _ e h => ⟨_, e ▸ h, rfl⟩, fun _ _ _ _ e h => ⟨_, _, e ▸ h, id, rfl⟩, fun _ _ e h => e ▸ h⟩
  exact ⟨⟨F, fun t a => ⟨t, covered _ a, a, Eq, sim, rfl⟩⟩,
    ⟨F, fun t m => ⟨t, covered _ (.inr ⟨true, m⟩), m, Eq, sim, rfl⟩⟩⟩

theorem counter_separates :
    Many counter (.inl 0) ∧ ¬ Bounded counter (.inl 0) ∧ ¬ counter.Inf (.inl 0) ∧ Stall counter (.inl 0) := by
  have all : Many counter (.inl 0) := fun n => can_le (earn n 0) (by omega)
  have no : ¬ counter.Inf (.inl 0) := by
    intro h
    obtain ⟨a, u, _, m, hi⟩ := h.unfold
    obtain ⟨b, hb⟩ := bounded_of_inf hi
    have many : Many counter u := many_iff.mpr fun n => ⟨b, hb n⟩
    have out : ∃ k, u = .inr k := by
      rcases a with k | (_ | k)
      · exact ⟨k, m.2⟩
      · cases m.2
      · exact ⟨k, m.2⟩
    obtain ⟨k, hk⟩ := out
    exact Nat.not_succ_le_self k (spent (many (k + 1)) k hk)
  exact ⟨all, fun h => no ((inf_iff_bounded (fun s _ => counter_reps s)).mpr h), no,
    stall_of_failure all no (fun s _ => (counter_reps s).1) (fun _ => 0)
      (fun _ _ _ => le_rfl) (fun _ _ m => Bool.noConfusion m.1)⟩

end Proofs

end SSA.Sys.MarkBudget
