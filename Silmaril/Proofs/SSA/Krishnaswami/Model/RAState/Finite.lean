module

public import Mathlib.Data.Finset.Basic

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAState.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
Silmaril generalizes Neel Krishnaswami’s update and union proofs to finite maps
with a default value. Timestamps default to zero and partial maps to `none`.
-/

public section

namespace SSA.RA

variable {α β : Type} [DecidableEq α] {z : β} {f g : α → β}

theorem proof_finite_update (hf : ∃ s : Finset α, ∀ a, f a ≠ z → a ∈ s) (x : α) (v : β) :
    ∃ s : Finset α, ∀ a, (if a = x then v else f a) ≠ z → a ∈ s := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨insert x s, fun a ha => ?_⟩
  by_cases e : a = x
  · rw [e]
    exact Finset.mem_insert_self _ _
  · rw [ite_eq_right e] at ha
    exact Finset.mem_insert_of_mem (hs a ha)

theorem proof_finite_merge (merge : β → β → β) (hz : merge z z = z)
    (hf : ∃ s : Finset α, ∀ a, f a ≠ z → a ∈ s) (hg : ∃ t : Finset α, ∀ a, g a ≠ z → a ∈ t) :
    ∃ s : Finset α, ∀ a, merge (f a) (g a) ≠ z → a ∈ s := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨s ∪ t, fun a ha => ?_⟩
  by_cases h : f a = z
  · exact Finset.mem_union_right _ (ht a (fun h' => ha (by rw [h, h', hz])))
  · exact Finset.mem_union_left _ (hs a h)

end SSA.RA
