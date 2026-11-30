module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A regular hexagon in the Euclidean plane -/

@[expose] public section

namespace Silmaril.Science.Geodesy.PlanarHex

noncomputable section

abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- Unit vertices, starting on the positive x-axis and proceeding counterclockwise
in increments of 60 degrees. -/
def unitVertex (i : Fin 6) : Point :=
  let h := Real.sqrt 3 / 2
  WithLp.toLp 2 (![![1, 0], ![1 / 2, h], ![-(1 / 2), h], ![-1, 0],
    ![-(1 / 2), -h], ![1 / 2, -h]] i)

/-- Translate and scale the six vertices by center and circumradius. -/
def vertex (center : Point) (radius : ℝ) (i : Fin 6) : Point :=
  center + radius • unitVertex i

/-- The filled regular hexagon, including its edges and vertices. The geometric
circumradius is the given scale when it is nonnegative. At zero it is a point. -/
def hexagon (center : Point) (radius : ℝ) : Set Point :=
  convexHull ℝ (Set.range (vertex center radius))

end

end Silmaril.Science.Geodesy.PlanarHex
