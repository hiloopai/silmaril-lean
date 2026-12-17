module

import Silmaril.SSA.KrishnaswamiUnifPrefix.Run.SysSeqReach.Thms

/-! Client of Neel Krishnaswami’s marked-segment theorem at dc3d3179.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/krishnaswami-unif-prefix.md`. -/

namespace SSA.UnifPrefixTests

/-- Each segment starts and ends at false. A mark is possible only inside the segment. -/
def cycle (enabled : Bool) : Sys Bool where
  step s t := s = false ∧ t = true
  move s b t := s = true ∧ b = enabled ∧ t = false
  bot _ := False

theorem no_direct_edge (b : Bool) : ¬ (cycle b).tr false false := by
  simp [Sys.tr, cycle]

theorem marked_segments : (cycle true).Inf false := by
  have go : (cycle true).Reach false true := .single (.inl ⟨rfl, rfl⟩)
  exact Sys.Inf.of_seq_reach (f := fun _ => false) (fun _ => .refl _)
    (fun i => ⟨i, Nat.le_refl i, true, false, go, ⟨rfl, rfl, rfl⟩, .refl _⟩) 0

/-- Reachability, even by a nonempty cycle, gives no guarantee of a mark. -/
theorem unmarked_segments : (cycle false).Reach false false ∧ ¬ (cycle false).Inf false := by
  have go : (cycle false).Reach false true := .single (.inl ⟨rfl, rfl⟩)
  refine ⟨go.tail (.inr ⟨false, rfl, rfl, rfl⟩), ?_⟩
  rintro ⟨I, h, next⟩
  obtain ⟨_, _, _, mark, _⟩ := next false h
  cases mark.2.1

end SSA.UnifPrefixTests
