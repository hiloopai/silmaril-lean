module

import Silmaril.Numeric.Approx.Ball.Thms
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.NormNum

/-! # Boundary, transport and arithmetic regressions -/

open Silmaril.Numeric.Approx

-- Closed boundary, empty negative radius and the zero-radius singleton.
example : (2 : ℝ) ∈ (Ball.mk 1 1).points dist := by
  norm_num [Ball.mem_points, Real.dist_eq]

example (x : ℂ) : x ∉ (Ball.mk 0 (-1)).points dist :=
  fun h => (by norm_num : ¬ (0 : ℝ) ≤ -1) (Ball.radius_nonneg h)

example (x y : ℚ) : x ∈ (Ball.mk y 0).points dist ↔ x = y := Ball.mem_zero

-- A distance that ignores one coordinate does not separate points.
example : ((0, 1) : ℝ × ℝ) ∈ (Ball.mk (0, 0) 0).points (fun x y => dist x.1 y.1) := by
  simp

-- The same center data can be interpreted with a rescaled distance.
example (a : Ball ℝ ℝ) :
    Set.MapsTo id (a.points dist) ((a.map id 2).points (fun x y => 2 * dist x y)) :=
  Ball.mapsTo (by norm_num) (fun _ _ => le_rfl)

-- Composition uses bounds around the computed centers.
example (a b c : Ball ℂ ℝ) {x y z : ℂ}
    (hx : x ∈ a.points dist) (hy : y ∈ b.points dist) (hz : z ∈ c.points dist) :
    x * y + z ∈ ((a.mul b).add c).points dist :=
  Ball.add_mem (Ball.mul_mem hx hy) hz

example (a b : Ball ℚ ℝ) {x y : ℚ} (hx : x ∈ a.points dist) (hy : y ∈ b.points dist) :
    x * y ∈ (a.mul b).points dist :=
  Ball.mul_mem hx hy

-- At zero centers the cross term is the *whole* product radius.
example : ((Ball.mk (0 : ℝ) 2).mul (Ball.mk 0 3)).radius = 6 := by
  norm_num [Ball.mul, Ball.mulRadius]

-- Different exact representations in all three positions.
example : toValue (3 / 2 : ℚ) ∈ enclose
    (Ball.mk (Silmaril.Numeric.Exact.Dyadic.ofScaled 1 0)
      (Silmaril.Numeric.Exact.Decimal.ofScaled 5 (-1))) :=
  (Ball.contains_iff _ _).mp (by decide +kernel)

example : (Ball.mk (0 : ℚ) (⊤ : General ℚ)).contains (0 : ℚ) = false := by decide +kernel
example : (Ball.mk (⊥ : General ℚ) (1 : ℚ)).contains (0 : ℚ) = false := by decide +kernel
example : (Ball.mk (0 : ℚ) (1 : ℚ)).contains (nan : General ℚ) = false := by decide +kernel

example (c : ℚ) : IsPoint (Ball.mk c (0 : ℝ)) := ⟨toValue c, Ball.enclose_zero c⟩

-- Compose well-formed pre-balls, then round the center and the radius once.
example (a b : CertifiedBall dist (id : ℂ → ℂ) ℚ) (dst : Ball ℂ ℚ)
    (h : (a.mul b).radius + dist (a.mul b).approxCenter dst.center ≤ toReal dst.radius) :
    a.center * b.center ∈ (dst.interpret id).points dist :=
  ((a.mul b).store (other := id) dst h).center_mem

-- Exact rational product reaches its boundary at (-2 - 1) * (3 + 1).
example : ((Ball.mk (-2) 1).mulRat (Ball.mk 3 1)).contains (-12 : ℚ) = true := by decide +kernel
example : ((Ball.mk (-2) 1).mulRat (Ball.mk 3 1)).contains (-13 : ℚ) = false := by decide +kernel
