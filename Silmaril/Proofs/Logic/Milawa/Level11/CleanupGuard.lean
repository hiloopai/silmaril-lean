module

public import Silmaril.Logic.Milawa.Level11.Cleanup.Guard.Defs

public section

namespace Silmaril.Milawa.Level11.Proofs

private theorem subset_of_all_contains {a b : Clause} (all : a.all b.contains = true) :
    a ⊆ b := by
  intro term mem
  simpa using List.all_eq_true.mp all term mem

private theorem removeSupersets_cover (done todo : Goals) {clause : Clause}
    (mem : clause ∈ done ++ todo) : ∃ small ∈ removeSupersets done todo, small ⊆ clause := by
  induction todo generalizing done clause with
  | nil => exact ⟨clause, by simpa [removeSupersets] using mem, fun _ h => h⟩
  | cons candidate tail ih =>
    unfold removeSupersets
    split
    · rename_i drop
      have splitMem := List.mem_append.mp mem
      have stays : clause ∈ done ++ tail ∨ clause = candidate := by
        rcases splitMem with earlier | later
        · exact .inl (List.mem_append_left _ earlier)
        · rcases List.mem_cons.mp later with same | other
          · exact .inr same
          · exact .inl (List.mem_append_right _ other)
      rcases stays with stays | same
      · exact ih done stays
      · subst clause
        have subsumer : ∃ other ∈ done ++ tail, other ⊆ candidate := by
          rcases Bool.or_eq_true_iff.mp drop with later | earlier
          · obtain ⟨other, present, sub⟩ := List.any_eq_true.mp later
            exact ⟨other, List.mem_append_right _ present, subset_of_all_contains sub⟩
          · obtain ⟨other, present, sub⟩ := List.any_eq_true.mp earlier
            exact ⟨other, List.mem_append_left _ present, subset_of_all_contains sub⟩
        obtain ⟨other, present, subset⟩ := subsumer
        obtain ⟨small, selected, smallSubset⟩ := ih done present
        exact ⟨small, selected, fun _ member => subset (smallSubset member)⟩
    · apply ih
      rcases List.mem_append.mp mem with earlier | later
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ earlier)
      · rcases List.mem_cons.mp later with same | other
        · subst clause
          exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_append_right _ other

private theorem deduplicate_subset (clause : Clause) : deduplicate clause ⊆ clause := by
  induction clause with
  | nil => exact fun _ h => h
  | cons head tail ih =>
    intro term mem
    unfold deduplicate at mem
    split at mem
    · exact List.mem_cons_of_mem _ (ih mem)
    · rcases List.mem_cons.mp mem with same | other
      · exact List.mem_cons.mpr (.inl same)
      · exact List.mem_cons_of_mem _ (ih other)

theorem cleanup_cover {old new : Goals} (result : cleanupGoals old = some new) :
    CleanupCover old new := by
  intro raw present
  dsimp
  intro noObvious noComplement
  let normalized := raw.map (normalizeNots false)
  let remaining := (old.map (List.map (normalizeNots false))).filter
    (fun clause => !(clause.any obvious || hasComplement clause))
  let stripped := remaining.map (List.filter (fun term => !absurdLiteral term))
  have remains : normalized ∈ remaining := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map_of_mem present, by simp [normalized, noObvious, noComplement]⟩
  let survivor := normalized.filter (fun term => !absurdLiteral term)
  have before : deduplicate survivor ∈ ([] : Goals) ++ stripped.map deduplicate :=
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem remains))
  obtain ⟨small, selected, subset⟩ := removeSupersets_cover [] (stripped.map deduplicate) before
  have eq : removeSupersets [] (stripped.map deduplicate) = new := by
    change (if stripped.any List.isEmpty then none
      else some (removeSupersets [] (stripped.map deduplicate))) = some new at result
    split at result
    · contradiction
    · exact Option.some.inj result
  exact ⟨small, eq ▸ selected, fun _ member =>
    (List.mem_filter.mp (deduplicate_subset survivor (subset member))).1⟩

end Silmaril.Milawa.Level11.Proofs
