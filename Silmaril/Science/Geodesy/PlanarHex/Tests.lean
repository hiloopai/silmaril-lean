module

import Silmaril.Science.Geodesy.PlanarHex.Thms

namespace Silmaril.Science.Geodesy.PlanarHex

example : Metric.diam (hexagon 0 3) = 6 := by
  have hr : (0 : ℝ) ≤ 3 := by norm_num
  rw [diam_hexagon 0 hr]
  norm_num

example (center x : Point) (hx : x ∈ hexagon center 0) : x = center :=
  dist_eq_zero.mp (le_antisymm (dist_center_le le_rfl hx) dist_nonneg)

end Silmaril.Science.Geodesy.PlanarHex
