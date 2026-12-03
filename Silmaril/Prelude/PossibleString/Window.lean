module

public import Silmaril.Prelude.PossibleString.Basic

/-! # Windows and consistency

A `Window α` has an explicit start and length.  Its coordinates are the half-open
interval `start … start + length`, and each tuple coordinate carries a set of
possible values.  `strideWindow` samples `start + stride * i`.  A zero stride
therefore repeats one source coordinate, while each tuple coordinate still has
its own independent set of choices.  The empty window has no observations and
is handled by the same definitions.

`observe` accepts every window whose observed sets are contained in a point.
`marginal` collects values from all observed windows.  Singleton observations are
included by `observe`, which makes these operations an adjunction and gives the
usual extensive, monotone, idempotent closure on window sets.
-/

@[expose] public section

namespace Silmaril.PossibleString

universe u v

variable {α : Type u} {β : Type v}

/-- A set-valued tuple observed at an explicit start and length. -/
structure Window (α : Type u) where
  /-- First logical coordinate. -/
  start : Nat
  /-- Number of coordinates, possibly zero. -/
  length : Nat
  /-- Possible values at each tuple coordinate. -/
  values : Fin length → Set α

/-- The coordinate sampled by a window tuple index. -/
def Window.coord (w : Window α) (j : Fin w.length) : Nat := w.start + j.1

/-- A window with no coordinates. -/
def emptyWindow (start : Nat) : Window α := ⟨start, 0, Fin.elim0⟩

/-- The canonical singleton observation at one coordinate. -/
def singletonWindow (i : Nat) (x : α) : Window α :=
  ⟨i, 1, fun _ => {x}⟩

/-- A window obtained by sampling a point at a fixed stride. -/
def strideWindow (p : Point α) (start stride length : Nat) : Window α :=
  ⟨start, length, fun j => p (start + stride * j.1)⟩

/-- The value sets of a window are contained in a point at their coordinates. -/
def Observes (p : Point α) (w : Window α) : Prop :=
  ∀ j, w.values j ⊆ p (w.coord j)

/-- All windows observed by a point, including empty and singleton observations. -/
def observe (p : Point α) : Set (Window α) := {w | Observes p w}

/-- The pointwise marginal obtained from every observed window. -/
def marginal (ws : Set (Window α)) : Point α := fun i =>
  {x | ∃ w ∈ ws, ∃ j : Fin w.length, w.coord j = i ∧ x ∈ w.values j}

/-- Saturate a family of windows by all windows allowed by its marginals. -/
def saturate (ws : Set (Window α)) : Set (Window α) := observe (marginal ws)

/-- A family of windows is consistent when it is closed under saturation. -/
def Consistent (ws : Set (Window α)) : Prop := saturate ws = ws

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
