module

public import Silmaril.Science.Geodesy.CellCover.Defs

namespace Silmaril.Proofs.Science.Geodesy.CellCover

open Silmaril.Science.Geodesy.CellCover

variable {Cell Point : Type*} [PseudoMetricSpace Point]
  {geometry : CellGeometry Cell Point} {boundary : Boundary} {cell : Cell} {radius : ℝ}

public theorem dist_le_twice_radius (bound : RadiusBound geometry boundary cell radius)
    {x y : Point} (hx : x ∈ geometry.footprint boundary cell)
    (hy : y ∈ geometry.footprint boundary cell) : dist x y ≤ 2 * radius := by
  calc
    dist x y ≤ dist x (geometry.representative cell) + dist y (geometry.representative cell) :=
      dist_triangle_right _ _ _
    _ ≤ radius + radius := add_le_add (bound.dist_le hx) (bound.dist_le hy)
    _ = 2 * radius := (two_mul radius).symm

end Silmaril.Proofs.Science.Geodesy.CellCover
