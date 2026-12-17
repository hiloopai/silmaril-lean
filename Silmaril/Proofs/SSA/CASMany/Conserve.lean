module

public import Silmaril.SSA.CASMany.Count.Defs

public section
namespace SSA.CASMany.Proofs

variable {I : Type} [DecidableEq I] {s : Finset I} {b c : Tally I} {i : I}

omit [DecidableEq I] in
theorem start : Valid s (initial s) := by
  refine ⟨fun _ h => h, fun _ _ => le_rfl, rfl, fun _ h e => (e h).elim, ?_⟩
  exact fun _ h => (Nat.not_lt_zero _ h).elim

private theorem win (h : Valid s b) (hi : i ∈ b.pending) (eq : b.value i = b.writes) :
    Valid s (b.win i) := by
  unfold Tally.win
  refine ⟨(Finset.erase_subset ..).trans h.sub, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact Nat.le_succ_of_le (h.expect _ (Finset.mem_of_mem_erase ha))
  · change (b.pending.erase i).card + (b.writes + 1) = s.card
    rw [← h.count, ← Finset.card_erase_add_one hi]
    omega
  · intro a ha hn
    by_cases e : a ∈ b.pending
    · exact Nat.lt_succ_of_le (h.expect a e)
    · exact Nat.lt_succ_of_lt (h.old a ha e)
  · intro k hk
    change ∃! a, a ∈ s ∧ a ∉ b.pending.erase i ∧ b.value a = k
    obtain lt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)
    · obtain ⟨a, ⟨hs, ha, hv⟩, uniq⟩ := h.once k lt
      refine ⟨a, ⟨hs, fun e => ha (Finset.mem_of_mem_erase e), hv⟩, ?_⟩
      rintro x ⟨hx, no, ev⟩
      have ne : x ≠ i := by rintro rfl; omega
      exact uniq x ⟨hx, fun e => no (Finset.mem_erase.mpr ⟨ne, e⟩), ev⟩
    · refine ⟨i, ⟨h.sub hi, by simp, eq⟩, ?_⟩
      rintro x ⟨hx, no, ev⟩
      by_contra ne
      have := h.old x hx (fun e => no (Finset.mem_erase.mpr ⟨ne, e⟩))
      omega

private theorem miss (h : Valid s b) (hi : i ∈ b.pending) (j : ℕ) (le : j ≤ b.writes) :
    Valid s (b.miss i j) := by
  have fixed (a : I) (ha : a ∉ b.pending) : (b.miss i j).value a = b.value a :=
    Function.update_of_ne (show a ≠ i from fun eq => ha (eq ▸ hi)) _ _
  refine ⟨h.sub, ?_, h.count, ?_, ?_⟩
  · intro a ha
    by_cases e : a = i
    · simpa [Tally.miss, e] using le
    · simpa [Tally.miss, e] using h.expect a ha
  · intro a ha hn
    rw [fixed a hn]
    exact h.old a ha hn
  · intro k hk
    obtain ⟨a, ⟨hs, ha, hv⟩, uniq⟩ := h.once k hk
    refine ⟨a, ⟨hs, ha, (fixed a ha).trans hv⟩, ?_⟩
    rintro x ⟨hx, hn, eq⟩
    exact uniq x ⟨hx, hn, (fixed x hn).symm.trans eq⟩

theorem conserve {sc : Bool} (h : Valid s b) (tr : Turn sc b i c) : Valid s c := by
  cases tr with
  | win hi e => exact win h hi e
  | miss j hi _ le _ => exact miss h hi j le

end SSA.CASMany.Proofs
