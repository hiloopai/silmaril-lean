module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Defs

/-!
# Concatenate cuts without losing the outside marks

Independent work on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (T5),
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ScriptLimit

namespace Proofs

variable {U : Type} {S : Sys U} {a b c : U}

theorem prepend (h : S.Reach a b) (m : ThroughMark S b c) : ThroughMark S a c := by
  obtain ⟨s, t, pre, mark, post⟩ := m
  exact ⟨s, t, h.trans pre, mark, post⟩

theorem append (m : ThroughMark S a b) (h : S.Reach b c) : ThroughMark S a c := by
  obtain ⟨s, t, pre, mark, post⟩ := m
  exact ⟨s, t, pre, mark, post.trans h⟩

variable {due : ℕ → Prop} {P : ℕ → U → Prop}
  (next : ∀ i s, P i s → S.Inf s ∨ ∃ j t, i < j ∧ P j t ∧ S.Reach s t ∧
    (∀ m, i ≤ m → m < j → due m → ThroughMark S s t))

include next in
/-- Stop at the first cut crossing a chosen mark. Induction is
on a finite interval of the schedule, independent of step counts. -/
private theorem until_mark {m : ℕ} (hm : due m) (n : ℕ) :
    ∀ i s, m ≤ i + n → i ≤ m → P i s → S.Inf s ∨ ∃ j t, P j t ∧ ThroughMark S s t := by
  induction n with
  | zero =>
    intro i s close prior h
    rcases next i s h with yes | ⟨j, t, gt, hj, _, take⟩
    · exact .inl yes
    exact .inr ⟨j, t, hj, take m prior (lt_of_le_of_lt close gt) hm⟩
  | succ n ih =>
    intro i s close prior h
    rcases next i s h with yes | ⟨j, t, gt, hj, path, take⟩
    · exact .inl yes
    by_cases hit : m < j
    · exact .inr ⟨j, t, hj, take m prior hit hm⟩
    rcases ih j t (by omega) (le_of_not_gt hit) hj with yes | ⟨k, r, hk, mark⟩
    · exact .inl (Sys.Inf.of_reach path yes)
    exact .inr ⟨k, r, hk, prepend path mark⟩

include next in
theorem limit (often : ∀ i, ∃ j ≥ i, due j) {i} (start : P i a) : S.Inf a := by
  let I := fun s => S.Inf s ∨ ∃ j t, S.Reach s t ∧ P j t
  refine ⟨I, .inr ⟨i, a, .refl _, start⟩, ?_⟩
  intro s h
  have done (h : S.Inf s) : ∃ u v, S.Reach s u ∧ S.move u true v ∧ I v := by
    obtain ⟨u, v, path, mark, tail⟩ := h.unfold
    exact ⟨u, v, path, mark, .inl tail⟩
  rcases h with yes | ⟨k, t, walk, ht⟩
  · exact done yes
  obtain ⟨m, ge, hm⟩ := often k
  rcases until_mark next hm (m - k) k t (by omega) ge ht with yes | ⟨j, r, hr, u, v, pre, mark, post⟩
  · exact done (Sys.Inf.of_reach walk yes)
  exact ⟨u, v, walk.trans pre, mark, .inr ⟨j, r, post, hr⟩⟩

end Proofs
end SSA.Designated.SC.Std.ScriptLimit
