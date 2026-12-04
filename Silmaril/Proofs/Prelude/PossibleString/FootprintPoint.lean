module

public import Silmaril.Prelude.PossibleString.Footprint.Point.Defs
import Silmaril.Prelude.Footprint.Thms

/-! Proofs for `Silmaril.Prelude.PossibleString.Footprint.Point.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.PossibleString.FootprintPoint

open Silmaril.PossibleString Silmaril.PossibleString.Footprint Silmaril.Footprint

universe u

variable {α : Type u} {p q : Point α} {s t : Footprint} {i : Nat}

private theorem restrict_of_mem (h : i ∈ s) (p : Point α) : restrict s.cells p i = p i := by
  simp [restrict, show i ∈ s.cells from h]

private theorem restrict_of_not_mem (h : i ∉ s) (p : Point α) : restrict s.cells p i = ∅ := by
  simp [restrict, show i ∉ s.cells from h]

theorem restrict_mono' (hst : s ≤ t) (hpq : p ≤ q) :
    restrict s.cells p ≤ restrict t.cells q := fun i => by
  by_cases hs : i ∈ s
  · rw [restrict_of_mem hs, restrict_of_mem (hst hs)]; exact hpq i
  · rw [restrict_of_not_mem hs]; exact Set.empty_subset _

theorem restrict_restrict' (s t : Footprint) (p : Point α) :
    restrict s.cells (restrict t.cells p) = restrict (s ⊓ t).cells p := by
  funext i
  by_cases hs : i ∈ s
  · by_cases ht : i ∈ t
    · rw [restrict_of_mem hs, restrict_of_mem ht, restrict_of_mem (s := s ⊓ t) ⟨hs, ht⟩]
    · rw [restrict_of_mem hs, restrict_of_not_mem ht,
        restrict_of_not_mem (s := s ⊓ t) fun h => ht h.2]
  · rw [restrict_of_not_mem hs, restrict_of_not_mem (s := s ⊓ t) fun h => hs h.1]

theorem restrict_eq_self_iff' : restrict s.cells p = p ↔ ofSupport p ≤ s := by
  constructor
  · intro h i hi
    by_contra hs
    have := congrFun h i
    rw [restrict_of_not_mem hs] at this
    exact Set.not_nonempty_empty (this ▸ hi : (∅ : Set α).Nonempty)
  · intro h
    funext i
    by_cases hs : i ∈ s
    · exact restrict_of_mem hs p
    · rw [restrict_of_not_mem hs]
      exact (Set.not_nonempty_iff_eq_empty.1 fun hi => hs (h hi)).symm

theorem erase_eq_self_iff' : Silmaril.PossibleString.Footprint.erase s p = p ↔ Disjoint (ofSupport p) s := by
  rw [erase, restrict_eq_self_iff', disjoint_iff_forall_mem]
  exact ⟨fun h i hi hs => h hi hs, fun h i hi hs => h i hi hs⟩

private theorem overwrite_of_mem (h : i ∈ s) (q p : Point α) : Silmaril.PossibleString.Footprint.overwrite s q p i = q i := by
  show restrict s.cells q i ∪ restrict sᶜ.cells p i = q i
  rw [restrict_of_mem h, restrict_of_not_mem (s := sᶜ) (not_not.2 h), Set.union_empty]

private theorem overwrite_of_not_mem (h : i ∉ s) (q p : Point α) : Silmaril.PossibleString.Footprint.overwrite s q p i = p i := by
  show restrict s.cells q i ∪ restrict sᶜ.cells p i = p i
  rw [restrict_of_not_mem h, restrict_of_mem (s := sᶜ) h, Set.empty_union]

theorem le_patch_right_of_disjoint' (h : Disjoint (ofSupport q) (ofSupport p)) :
    p ≤ patch q p := by
  intro i x hx
  have hq : i ∉ ofSupport q := fun hq => (disjoint_iff_forall_mem.1 h) i hq ⟨x, hx⟩
  rw [patch, overwrite_of_not_mem hq]
  exact hx

theorem overwrite_eq_patch' (s : Footprint) (q p : Point α) :
    Silmaril.PossibleString.Footprint.overwrite s q p = patch (restrict s.cells q) (Silmaril.PossibleString.Footprint.erase s p) := by
  funext i
  by_cases hs : i ∈ s
  · by_cases hq : (q i).Nonempty
    · have hr : i ∈ ofSupport (restrict s.cells q) := by
        show (restrict s.cells q i).Nonempty
        rwa [restrict_of_mem hs]
      rw [overwrite_of_mem hs, patch, overwrite_of_mem hr, restrict_of_mem hs]
    · have hr : i ∉ ofSupport (restrict s.cells q) := by
        show ¬ (restrict s.cells q i).Nonempty
        rwa [restrict_of_mem hs]
      rw [overwrite_of_mem hs, patch, overwrite_of_not_mem hr, erase,
        restrict_of_not_mem (s := sᶜ) (not_not.2 hs)]
      exact Set.not_nonempty_iff_eq_empty.1 hq
  · have hr : i ∉ ofSupport (restrict s.cells q) := by
      show ¬ (restrict s.cells q i).Nonempty
      rw [restrict_of_not_mem hs]
      exact Set.not_nonempty_empty
    rw [overwrite_of_not_mem hs, patch, overwrite_of_not_mem hr, erase,
      restrict_of_mem (s := sᶜ) hs]

end Silmaril.Proofs.Prelude.PossibleString.FootprintPoint
