module

import Silmaril.Science.Geodesy.CellCover.Thms
import Mathlib.Tactic.Linarith

namespace Silmaril.Science.Geodesy.CellCover.Tests

private inductive Side where
  | west
  | east

private def geometry : CellGeometry Side ℝ where
  owned
    | .west => Set.Icc (-1) 0
    | .east => Set.Ioc 0 1
  closed
    | .west => Set.Icc (-1) 0
    | .east => Set.Icc 0 1
  owned_subset_closed
    | .west => Set.Subset.rfl
    | .east => fun _ hx => ⟨hx.1.le, hx.2⟩
  isClosed
    | .west => isClosed_Icc
    | .east => isClosed_Icc
  representative
    | .west => -1
    | .east => 1

private theorem zero_mem_closed (c : Side) : (0 : ℝ) ∈ geometry.closed c := by
  cases c
  · exact ⟨neg_nonpos.mpr zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

-- The owned sets are disjoint, while both closed footprints include the seam.
example : geometry.OwnedDisjoint Set.univ := by
  have apart : Disjoint (geometry.owned .west) (geometry.owned .east) := by
    apply Set.disjoint_left.mpr
    intro x hw he
    exact (not_lt_of_ge hw.2) he.1
  intro a _ b _ ne
  cases a <;> cases b
  · exact (ne rfl).elim
  · exact apart
  · exact apart.symm
  · exact (ne rfl).elim

example : (geometry.closed .west ∩ geometry.closed .east).Nonempty :=
  ⟨0, zero_mem_closed .west, zero_mem_closed .east⟩

private def ancestor (parent child : Side) : Prop := parent = .west ∧ child = .east

-- The logical edge is valid even though the east cell extends outside the west cell.
example : ancestor .west .east ∧ ¬ geometry.Nested .closed .west .east := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro nested
  have east : (1 : ℝ) ∈ geometry.closed .east := ⟨zero_le_one, le_rfl⟩
  have west : (1 : ℝ) ∈ geometry.closed .west := nested east
  exact (not_le_of_gt zero_lt_one) west.2

private def seam : Set ℝ := {0}

private def boundaryChoice (c : Side) : CoverChoice geometry .closed seam Set.univ where
  cell _ := c
  cell_mem _ := Set.mem_univ _
  point_mem x := by
    have hx : x.val = 0 := Set.mem_singleton_iff.mp x.property
    rw [hx]
    exact zero_mem_closed c

private def origin : seam := ⟨0, Set.mem_singleton 0⟩

example : Covers geometry .closed seam Set.univ := (boundaryChoice .west).covers

example : (boundaryChoice .west).representative origin ≠
    (boundaryChoice .east).representative origin := by
  change (-1 : ℝ) ≠ 1
  linarith

private theorem unit_radius (c : Side) : RadiusBound geometry .closed c 1 := by
  refine ⟨zero_le_one, ?_⟩
  intro x hx
  cases c
  · change (-1 : ℝ) ≤ x ∧ x ≤ 0 at hx
    change dist x (-1 : ℝ) ≤ 1
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · change (0 : ℝ) ≤ x ∧ x ≤ 1 at hx
    change dist x (1 : ℝ) ≤ 1
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

example (c : Side) : Metric.diam (geometry.footprint .closed c) ≤ 2 * (1 : ℝ) :=
  diam_le_twice_radius (unit_radius c)

example (c : Side) (x : seam) : dist x.val ((boundaryChoice c).representative x) ≤ 1 :=
  (boundaryChoice c).dist_to_representative_le (fun d _ => unit_radius d) x

example (c : Side) : dist (1 : ℝ) ((boundaryChoice c).representative origin) ≤ 1 + 1 := by
  have modelError : dist (1 : ℝ) (0 : ℝ) ≤ 1 := by rw [Real.dist_eq, sub_zero, abs_one]
  exact (boundaryChoice c).dist_to_representative_le_add_model_error (fun d _ => unit_radius d)
    (reference := fun _ : Unit => 1) (model := fun _ => origin) (fun _ => modelError) ()

end Silmaril.Science.Geodesy.CellCover.Tests
