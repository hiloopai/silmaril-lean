module

public import Silmaril.Prelude.Vec3.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Real Cartesian geometry

Use `Euclidean3` (`EuclideanSpace ℝ (Fin 3)`) for Mathlib's Euclidean
`‖v‖`, `dist`, `⟪u, v⟫` (scope `RealInnerProductSpace`), `Metric.ball`,
and `Metric.closedBall`. Construct vectors with `!₂[x, y, z]` and use
Mathlib's `LinearIsometryEquiv` for linear isometries.

`Point` and `Vec3 ℝ` store coordinates in x, y, z order. Their standard
norm and metric are the supremum ones on functions. Use `toEuclidean` and
`ofEuclidean` to cross a coordinate API boundary, or use `Geometry3.norm`
and `Geometry3.distance` on coordinates. The conversion preserves the
coordinates in the same frame and is linear via `euclideanEquiv`.
`Silmaril.Prelude.Geometry3.Thms` supplies
the norm, distance, dot product, and ball rewrite lemmas.
-/

@[expose] public section

namespace Silmaril.Geometry3

noncomputable section

/-- A point in a fixed Cartesian frame. -/
abbrev Point := Vec3 ℝ

/-- Mathlib's Euclidean 3-space. -/
abbrev Euclidean3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinate-preserving linear equivalence to mathlib's Euclidean space. -/
def euclideanEquiv : Point ≃ₗ[ℝ] Euclidean3 :=
  (WithLp.linearEquiv 2 ℝ Point).symm

abbrev toEuclidean (p : Point) : Euclidean3 := euclideanEquiv p

abbrev ofEuclidean (p : Euclidean3) : Point := euclideanEquiv.symm p

/-- The Euclidean length of a vector. -/
def norm (v : Vec3 ℝ) : ℝ := ‖toEuclidean v‖

/-- The Euclidean distance between two points. -/
def distance (p q : Point) : ℝ := dist (toEuclidean p) (toEuclidean q)

/-- The closed axis-aligned box with coordinatewise lower and upper bounds.
If a lower coordinate exceeds its upper bound, the box is empty. -/
def box (lower upper : Point) : Set Point := Set.Icc lower upper

/-- The closed halfspace given by `normal · p ≤ offset`.
The inequality also defines the set when the normal is zero. -/
def halfspace (normal : Vec3 ℝ) (offset : ℝ) : Set Point := {p | normal.dot p ≤ offset}

/-- The open Euclidean ball of points at distance strictly below `radius`. -/
def ball (center : Point) (radius : ℝ) : Set Point := {p | distance p center < radius}

/-- The closed Euclidean ball of points at distance at most `radius`. -/
def closedBall (center : Point) (radius : ℝ) : Set Point := {p | distance p center ≤ radius}

/-- Apply a Euclidean linear isometry to Cartesian coordinates.
This includes reflections. Translations use ordinary pointwise addition. -/
def transform (f : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3) (p : Point) : Point :=
  ofEuclidean (f (toEuclidean p))

end

end Silmaril.Geometry3
