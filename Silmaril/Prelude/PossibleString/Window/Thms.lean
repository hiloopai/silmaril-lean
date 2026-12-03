module

public import Silmaril.Prelude.PossibleString.Window.Defs

@[expose] public section

namespace Silmaril.PossibleString

universe u v

variable {α : Type u} {β : Type v}

theorem strideWindow_source_observes (p : Point α) (start stride length : Nat) :
    StridedObserves p (strideWindow p start stride length) := by
  intro j
  exact Set.Subset.rfl

theorem strideWindow_step_one (p : Point α) (start length : Nat) :
    (strideWindow p start 1 length).toWindow = pointWindow p start length := by
  cases length <;> simp [strideWindow, StridedWindow.toWindow, pointWindow]

theorem strideWindow_source_coord (p : Point α) (start stride length : Nat)
    (j : Fin length) :
    (strideWindow p start stride length).sourceCoord j = start + stride * j.1 := rfl

theorem strideWindow_distinct_cells :
    (strideWindow (fun i => if i = 2 then ({10} : Set Nat) else if i = 4 then {20} else ∅)
      2 2 2).values ⟨0, by decide⟩ = {10} ∧
    (strideWindow (fun i => if i = 2 then ({10} : Set Nat) else if i = 4 then {20} else ∅)
      2 2 2).values ⟨1, by decide⟩ = {20} := by
  simp [strideWindow]

theorem strideWindow_zero_stride :
    (strideWindow (fun i => if i = 3 then ({10, 20} : Set Nat) else ∅) 3 0 2).values
      ⟨0, by decide⟩ = ({10, 20} : Set Nat) ∧
    (strideWindow (fun i => if i = 3 then ({10, 20} : Set Nat) else ∅) 3 0 2).values
      ⟨1, by decide⟩ = ({10, 20} : Set Nat) := by
  simp [strideWindow]

theorem strideWindow_empty_length (p : Point α) (start stride : Nat) :
    (strideWindow p start stride 0).length = 0 ∧
      (strideWindow p start stride 0).toWindow = emptyWindow start := by
  constructor
  · rfl
  · apply congrArg (fun values => ({ start := start, length := 0, values := values } : Window α))
    funext j
    exact Fin.elim0 j

theorem observes_iff_mem_observe (p : Point α) (w : Window α) :
    Observes p w ↔ w ∈ observe p := Iff.rfl

theorem marginal_mem (ws : Set (Window α)) {w : Window α} (hw : w ∈ ws)
    (j : Fin w.length) : w.values j ⊆ marginal ws (w.coord j) := by
  intro x hx
  exact ⟨w, hw, j, rfl, hx⟩

theorem singleton_observes_iff (p : Point α) (i : Nat) (x : α) :
    singletonWindow i x ∈ observe p ↔ x ∈ p i := by
  constructor
  · intro h
    have hz : (0 : Nat) < 1 := by decide
    simpa [singletonWindow, Window.coord] using h ⟨0, hz⟩
  · intro h j
    have hj : j = ⟨0, by simp [singletonWindow]⟩ := Fin.eq_zero j
    subst j
    simpa [singletonWindow, Window.coord] using h

theorem marginal_observe (p : Point α) : marginal (observe p) = p := by
  funext i
  apply Set.Subset.antisymm
  · intro x hx
    rcases hx with ⟨w, hw, j, hcoord, hx⟩
    have hp := hw j hx
    simpa [hcoord] using hp
  · intro x hx
    refine ⟨singletonWindow i x, ?_, ⟨0, by simp [singletonWindow]⟩, ?_, ?_⟩
    · exact (singleton_observes_iff p i x).2 hx
    · simp [singletonWindow, Window.coord]
    · simp [singletonWindow]

theorem marginal_mono {s t : Set (Window α)} (h : s ⊆ t) : marginal s ≤ marginal t := by
  intro i x hx
  rcases hx with ⟨w, hw, j, hc, hv⟩
  exact ⟨w, h hw, j, hc, hv⟩

theorem observe_mono {p q : Point α} (h : p ≤ q) : observe p ⊆ observe q := by
  intro w hw j x hx
  exact h (w.coord j) (hw j hx)

/-- The window/point adjunction. -/
theorem marginal_le_iff {ws : Set (Window α)} {p : Point α} :
    marginal ws ≤ p ↔ ws ⊆ observe p := by
  constructor
  · intro h w hw j x hx
    exact h (w.coord j) ⟨w, hw, j, rfl, hx⟩
  · intro h i x hx
    rcases hx with ⟨w, hw, j, hc, hv⟩
    have hp := (h hw j) hv
    simpa [hc] using hp

theorem subset_saturate (ws : Set (Window α)) : ws ⊆ saturate ws := by
  intro w hw j x hx
  exact marginal_mem ws hw j hx

theorem saturate_mono {s t : Set (Window α)} (h : s ⊆ t) : saturate s ⊆ saturate t :=
  observe_mono (marginal_mono h)

theorem saturate_le_of_subset_consistent {s t : Set (Window α)} (h : s ⊆ t)
    (ht : Consistent t) : saturate s ⊆ t := by
  rw [← ht]
  exact saturate_mono h

theorem saturate_idem (ws : Set (Window α)) : saturate (saturate ws) = saturate ws := by
  simp only [saturate, marginal_observe]

theorem saturate_extensive (ws : Set (Window α)) : ws ⊆ saturate ws := subset_saturate ws

theorem consistent_saturate (ws : Set (Window α)) : Consistent (saturate ws) := saturate_idem ws

theorem consistent_iff_fixed (ws : Set (Window α)) : Consistent ws ↔ saturate ws = ws := Iff.rfl

/-- Consistent window families are closed under ordinary intersections. -/
theorem consistent_inter {s t : Set (Window α)} (hs : Consistent s) (ht : Consistent t) :
    Consistent (s ∩ t) := by
  apply Set.Subset.antisymm
  · intro w hw
    exact ⟨saturate_le_of_subset_consistent Set.inter_subset_left hs hw,
      saturate_le_of_subset_consistent Set.inter_subset_right ht hw⟩
  · intro w hw
    exact saturate_extensive (s ∩ t) hw

/-- The join in the lattice of consistent windows is saturation of union. -/
def saturatedJoin (s t : Set (Window α)) : Set (Window α) := saturate (s ∪ t)

theorem consistent_saturatedJoin (s t : Set (Window α)) :
    Consistent (saturatedJoin s t) := consistent_saturate _

theorem subset_saturatedJoin_left (s t : Set (Window α)) : s ⊆ saturatedJoin s t := by
  exact Set.Subset.trans Set.subset_union_left (saturate_extensive _)

theorem subset_saturatedJoin_right (s t : Set (Window α)) : t ⊆ saturatedJoin s t := by
  exact Set.Subset.trans Set.subset_union_right (saturate_extensive _)

theorem saturatedJoin_least {s t u : Set (Window α)} (hs : s ⊆ u) (ht : t ⊆ u)
    (hu : Consistent u) : saturatedJoin s t ⊆ u :=
  saturate_le_of_subset_consistent (Set.union_subset hs ht) hu

end Silmaril.PossibleString
