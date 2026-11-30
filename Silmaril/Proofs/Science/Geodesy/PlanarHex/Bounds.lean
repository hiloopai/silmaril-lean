module

public import Silmaril.Science.Geodesy.PlanarHex.Defs
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Science.Geodesy.PlanarHex

open Silmaril.Science.Geodesy.PlanarHex

private theorem norm_unitVertex (i : Fin 6) : ‖unitVertex i‖ = 1 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum : ∑ j : Fin 2, ‖unitVertex i j‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    fin_cases i <;>
      norm_num [unitVertex, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3)] <;>
      nlinarith
  rw [EuclideanSpace.norm_eq, hsum, Real.sqrt_one]

theorem dist_vertex_center (center : Point) {radius : ℝ} (hr : 0 ≤ radius) (i : Fin 6) :
    dist (vertex center radius i) center = radius := by
  rw [dist_eq_norm, vertex, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    norm_unitVertex, mul_one]

theorem isCompact_hexagon (center : Point) (radius : ℝ) : IsCompact (hexagon center radius) :=
  (Set.finite_range (vertex center radius)).isCompact_convexHull ℝ

theorem dist_center_le {center x : Point} {radius : ℝ} (hr : 0 ≤ radius)
    (hx : x ∈ hexagon center radius) : dist x center ≤ radius := by
  refine convexHull_min ?_ (convex_closedBall center radius) hx
  rintro _ ⟨i, rfl⟩
  exact Metric.mem_closedBall.mpr (dist_vertex_center center hr i).le

theorem dist_reportedCenter_le {center reportedCenter x : Point} {radius ε : ℝ} (hr : 0 ≤ radius)
    (hx : x ∈ hexagon center radius) (hc : dist center reportedCenter ≤ ε) :
    dist x reportedCenter ≤ radius + ε :=
  (dist_triangle x center reportedCenter).trans (add_le_add (dist_center_le hr hx) hc)

private theorem dist_opposite_vertices (center : Point) {radius : ℝ} (hr : 0 ≤ radius) :
    dist (vertex center radius 0) (vertex center radius 3) = 2 * radius := by
  have hopp : unitVertex 3 = -unitVertex 0 := by
    ext i
    fin_cases i <;> norm_num [unitVertex]
  rw [dist_eq_norm, vertex, vertex, hopp, smul_neg, add_sub_add_left_eq_sub, sub_neg_eq_add,
    ← two_smul ℝ, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hr, norm_unitVertex]
  norm_num

theorem diam_hexagon (center : Point) {radius : ℝ} (hr : 0 ≤ radius) :
    Metric.diam (hexagon center radius) = 2 * radius := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    intro x hx y hy
    calc
      dist x y ≤ dist x center + dist y center := dist_triangle_right _ _ _
      _ ≤ 2 * radius := by
        simpa [two_mul] using add_le_add (dist_center_le hr hx) (dist_center_le hr hy)
  · rw [← dist_opposite_vertices center hr]
    exact Metric.dist_le_diam_of_mem (isCompact_hexagon center radius).isBounded
      (subset_convexHull ℝ _ ⟨0, rfl⟩) (subset_convexHull ℝ _ ⟨3, rfl⟩)

end Silmaril.Proofs.Science.Geodesy.PlanarHex
