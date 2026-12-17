module

public import Silmaril.Proofs.SSA.CASMany.Budget

/-! After each write, let all remaining workers catch up before the
next write. The mismatch can always use the current value. -/

public section
namespace SSA.CASMany.Proofs

variable {I : Type} [DecidableEq I] {s : Finset I} {b : Tally I} {sc : Bool} {rank : I → ℕ}

private def Near (b : Tally I) := ∀ i ∈ b.pending, b.writes ≤ b.value i + 1
private def Follows (s : Finset I) (b : Tally I) (rank : I → ℕ) :=
  ∀ i ∈ s, i ∉ b.pending → b.value i = rank i

private theorem choose (cover : ∀ k < s.card, ∃ i ∈ s, rank i = k)
    (v : Valid s b) (follow : Follows s b rank) (near : Near b) (more : b.pending.Nonempty) :
    ∃ i c, Turn sc b i c ∧ c.budget + 1 = b.budget ∧ Follows s c rank ∧ Near c := by
  by_cases stale : ∃ i ∈ b.pending, b.value i < b.writes
  · obtain ⟨i, hi, lt⟩ := stale
    have inc : b.writes - b.value i = 1 := by have := near i hi; omega
    refine ⟨i, _, .miss b.writes hi lt le_rfl (fun _ => rfl), ?_, ?_, ?_⟩
    · simpa only [inc] using miss_cost hi lt le_rfl
    · intro a ha hn
      have ne : a ≠ i := fun eq => hn (eq ▸ hi)
      simpa only [Tally.miss, Function.update_of_ne ne] using follow a ha hn
    · intro a ha
      by_cases eq : a = i
      · simp [Tally.miss, eq]
      · simpa only [Tally.miss, Function.update_of_ne eq] using near a ha
  · have current (i) (hi : i ∈ b.pending) : b.value i = b.writes :=
      le_antisymm (v.expect i hi) (Nat.le_of_not_gt (fun lt => stale ⟨i, hi, lt⟩))
    have lt : b.writes < s.card := by
      have := v.count
      have := Finset.card_pos.mpr more
      omega
    obtain ⟨i, hi, rank_i⟩ := cover _ lt
    have pending : i ∈ b.pending := by
      by_contra hn
      have := v.old i hi hn
      have := follow i hi hn
      omega
    have e := current i pending
    refine ⟨i, _, .win pending e, win_cost v pending e, ?_, ?_⟩
    · intro a ha hn
      by_cases eq : a = i
      · subst a; exact e.trans rank_i.symm
      · exact follow a ha fun h => hn (Finset.mem_erase.mpr ⟨eq, h⟩)
    · intro a ha
      exact Nat.succ_le_succ (current a (Finset.mem_of_mem_erase ha)).ge

private theorem exhaust (cover : ∀ k < s.card, ∃ i ∈ s, rank i = k)
    (v : Valid s b) (follow : Follows s b rank) (near : Near b) :
    ∃ c, Run sc b b.budget c ∧ c.pending = ∅ ∧ ∀ i ∈ s, c.value i = rank i := by
  generalize eq : b.budget = n
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    by_cases e : b.pending = ∅
    · have zero : n = 0 := by simp [← eq, Tally.budget, triangular, e]
      rw [zero]
      exact ⟨b, .nil b, e, fun i hi => follow i hi (by simp [e])⟩
    obtain ⟨_, c, tr, cost, fc, nc⟩ := choose (sc := sc) cover v follow near (Finset.nonempty_iff_ne_empty.2 e)
    obtain ⟨d, r, post⟩ := ih c.budget (by omega) (conserve v tr) fc nc rfl
    rw [← eq, ← cost]
    exact ⟨d, .step tr r, post⟩

theorem sharp (sc : Bool) (cover : ∀ k < s.card, ∃ i ∈ s, rank i = k) :
    ∃ c, Run sc (initial s) (triangular s.card) c ∧ c.pending = ∅ ∧ ∀ i ∈ s, c.value i = rank i := by
  simpa [Tally.budget, initial] using exhaust (sc := sc) cover start
    (fun i hi hn => (hn hi).elim) (fun _ _ => Nat.zero_le _)

theorem place {i : I} (hi : i ∈ s) {k : ℕ} (hk : k < s.card) :
    ∃ rank : I → ℕ, rank i = k ∧ ∀ j < s.card, ∃ a ∈ s, rank a = j := by
  let e := s.equivFin
  let f := e.trans (Equiv.swap (e ⟨i, hi⟩) ⟨k, hk⟩)
  refine ⟨fun a => if h : a ∈ s then (f ⟨a, h⟩).val else 0, ?_, ?_⟩
  · simp [hi, f]
  · intro j hj
    obtain ⟨⟨a, ha⟩, eq⟩ := f.surjective ⟨j, hj⟩
    exact ⟨a, ha, by simp [ha, eq]⟩

end SSA.CASMany.Proofs
