module

public import Silmaril.Science.Geodesy.PlanarHex.Defs
import Silmaril.Proofs.Science.Geodesy.PlanarHex.Bounds

public section

namespace Silmaril.Science.Geodesy.PlanarHex

theorem isCompact_hexagon (center : Point) (radius : ℝ) : IsCompact (hexagon center radius) :=
  Proofs.Science.Geodesy.PlanarHex.isCompact_hexagon center radius

theorem isClosed_hexagon (center : Point) (radius : ℝ) : IsClosed (hexagon center radius) :=
  (isCompact_hexagon center radius).isClosed

theorem dist_vertex_center (center : Point) {radius : ℝ} (hr : 0 ≤ radius) (i : Fin 6) :
    dist (vertex center radius i) center = radius :=
  Proofs.Science.Geodesy.PlanarHex.dist_vertex_center center hr i

/-- Replacing a point in the filled hexagon by its center incurs at most one circumradius. -/
theorem dist_center_le {center x : Point} {radius : ℝ} (hr : 0 ≤ radius)
    (hx : x ∈ hexagon center radius) : dist x center ≤ radius :=
  Proofs.Science.Geodesy.PlanarHex.dist_center_le hr hx

/-- An upper bound on the center location error adds to the circumradius. -/
theorem dist_reportedCenter_le {center reportedCenter x : Point} {radius ε : ℝ} (hr : 0 ≤ radius)
    (hx : x ∈ hexagon center radius) (hc : dist center reportedCenter ≤ ε) :
    dist x reportedCenter ≤ radius + ε :=
  Proofs.Science.Geodesy.PlanarHex.dist_reportedCenter_le hr hx hc

/-- The maximum Euclidean distance across the filled hexagon is twice its circumradius. -/
theorem diam_hexagon (center : Point) {radius : ℝ} (hr : 0 ≤ radius) :
    Metric.diam (hexagon center radius) = 2 * radius :=
  Proofs.Science.Geodesy.PlanarHex.diam_hexagon center hr

end Silmaril.Science.Geodesy.PlanarHex
