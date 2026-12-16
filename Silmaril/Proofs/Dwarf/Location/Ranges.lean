module

public import Silmaril.Dwarf.Location.Ranges.Defs

public section

namespace Silmaril.Proofs.Dwarf.Location

open Silmaril.Dwarf.Location

private theorem separated_iff (rs : List Span) (valid : ∀ r ∈ rs, r.lo < r.hi)
    (ordered : rs.Pairwise (fun a b => a.lo ≤ b.lo)) :
    separated rs = true ↔ rs.Pairwise Span.Disjoint := by
  induction rs with
  | nil => simp [separated]
  | cons a tail ih =>
    cases tail with
    | nil => simp [separated]
    | cons b bs =>
      rw [List.pairwise_cons] at ordered
      rw [separated, Bool.and_eq_true, decide_eq_true_eq, List.pairwise_cons,
        ih (fun r hr => valid r (List.mem_cons_of_mem _ hr)) ordered.2]
      constructor
      · rintro ⟨hab, rest⟩
        refine ⟨?_, rest⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact Or.inl hab
        · exact Or.inl (Nat.le_trans hab ((List.pairwise_cons.mp ordered.2).1 r hr))
      · rintro ⟨front, rest⟩
        have h := front b (by simp)
        have ab := ordered.1 b (by simp)
        have pos := valid b (by simp)
        exact ⟨h.resolve_right (by omega), rest⟩

theorem validRanges_iff (size : Size) (rs : List Span) :
    validRanges size rs = true ↔ ValidRanges size rs := by
  unfold validRanges ValidRanges
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  let le := fun a b : Span => decide (a.lo ≤ b.lo)
  have perm := List.mergeSort_perm rs le
  have sorted := List.pairwise_mergeSort (le := le)
    (by simp [le]; omega) (by simp [le]; omega) rs
  apply and_congr_right
  intro valid
  change separated (rs.mergeSort le) = true ↔ _
  rw [separated_iff _ (fun r hr => (valid r (perm.mem_iff.mp hr)).1)
    (by simpa only [le, decide_eq_true_eq] using sorted)]
  exact perm.pairwise_iff (fun h => Or.symm h)

private theorem covers_next (rs : List Span) (pc : Nat)
    (h : ∀ s ∈ rs, pc + 1 ≠ s.lo ∧ pc + 1 ≠ s.hi) :
    covers rs (pc + 1) = covers rs pc := by
  induction rs with
  | nil => rfl
  | cons s ss ih =>
    have hs := h s (by simp)
    have he : s.Contains (pc + 1) ↔ s.Contains pc := by unfold Span.Contains; omega
    have rest := ih (fun r hr => h r (by simp [hr]))
    simpa only [covers, List.any_cons, he] using
      congrArg (fun b => decide (s.Contains pc) || b) rest

theorem sameScope_iff (reported actual : List Span) :
    sameScope reported actual = true ↔ SameScope reported actual := by
  have eqv (pc : Nat) : covers reported pc = covers actual pc ↔
      ((∃ s ∈ reported, s.Contains pc) ↔ (∃ s ∈ actual, s.Contains pc)) := by
    rw [Bool.eq_iff_iff]
    simp only [covers, List.any_eq_true, decide_eq_true_eq]
  simp only [sameScope, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, SameScope, ← eqv]
  constructor
  · rintro ⟨zero, ends⟩ pc
    induction pc with
    | zero => exact zero
    | succ pc ih =>
      by_cases hit : ∃ r ∈ reported ++ actual, pc + 1 = r.lo ∨ pc + 1 = r.hi
      · obtain ⟨r, hr, h | h⟩ := hit
        · rw [h]; exact (ends r hr).1
        · rw [h]; exact (ends r hr).2
      · have same : ∀ r ∈ reported ++ actual, pc + 1 ≠ r.lo ∧ pc + 1 ≠ r.hi := by
          grind
        rw [covers_next reported pc (fun r hr => same r (by simp [hr])),
          covers_next actual pc (fun r hr => same r (by simp [hr])), ih]
  · exact fun h => ⟨h 0, fun r _ => ⟨h r.lo, h r.hi⟩⟩

end Silmaril.Proofs.Dwarf.Location
