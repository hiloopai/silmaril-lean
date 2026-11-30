module

public import Mathlib.Topology.MetricSpace.Bounded
public import Silmaril.Science.Geodesy.CellCover.Defs
import Silmaril.Proofs.Science.Geodesy.CellCover.Bounds

/-! # Radius bounds and approximation by cell representatives -/

public section

namespace Silmaril.Science.Geodesy.CellCover

variable {Cell Point : Type*}

/-- A choice of a containing cell for each target point certifies coverage. -/
theorem CoverChoice.covers [TopologicalSpace Point] {geometry : CellGeometry Cell Point}
    {boundary : Boundary} {target : Set Point} {cells : Set Cell}
    (choice : CoverChoice geometry boundary target cells) : Covers geometry boundary target cells :=
  fun _ hx => ⟨choice.cell ⟨_, hx⟩, choice.cell_mem ⟨_, hx⟩, choice.point_mem ⟨_, hx⟩⟩

/-- Disjoint ownership makes the chosen cell unique at each target point. -/
theorem CoverChoice.cell_eq_of_ownedDisjoint [TopologicalSpace Point]
    {geometry : CellGeometry Cell Point} {target : Set Point} {cells : Set Cell}
    (a b : CoverChoice geometry .owned target cells) (disjoint : geometry.OwnedDisjoint cells)
    (x : target) : a.cell x = b.cell x :=
  Classical.byContradiction fun ne =>
    Set.disjoint_left.mp (disjoint (a.cell_mem x) (b.cell_mem x) ne) (a.point_mem x) (b.point_mem x)

variable [PseudoMetricSpace Point] {geometry : CellGeometry Cell Point} {boundary : Boundary}
  {cell : Cell} {radius : ℝ}

/-- A certified radius also bounds the footprint at any larger radius. -/
theorem RadiusBound.mono (bound : RadiusBound geometry boundary cell radius) {r : ℝ}
    (hle : radius ≤ r) : RadiusBound geometry boundary cell r :=
  ⟨bound.nonneg.trans hle, fun _ hx => (bound.dist_le hx).trans hle⟩

/-- An owned point obeys any radius certified on the closed footprint. -/
theorem RadiusBound.of_closed (bound : RadiusBound geometry .closed cell radius) :
    RadiusBound geometry .owned cell radius :=
  ⟨bound.nonneg, fun _ hx => bound.dist_le (geometry.owned_subset_closed cell hx)⟩

/-- A point of the footprint is within the certified radius of its
representative (in particular, its center if that is the chosen representative). -/
theorem dist_to_representative_le (bound : RadiusBound geometry boundary cell radius) {x : Point}
    (hx : x ∈ geometry.footprint boundary cell) :
    dist x (geometry.representative cell) ≤ radius :=
  bound.dist_le hx

/-- Any two points of a footprint are at most twice its certified radius apart. -/
theorem dist_le_twice_radius (bound : RadiusBound geometry boundary cell radius)
    {x y : Point} (hx : x ∈ geometry.footprint boundary cell)
    (hy : y ∈ geometry.footprint boundary cell) : dist x y ≤ 2 * radius :=
  Proofs.Science.Geodesy.CellCover.dist_le_twice_radius bound hx hy

/-- The metric diameter of the footprint is at most twice its certified radius. -/
theorem diam_le_twice_radius (bound : RadiusBound geometry boundary cell radius) :
    Metric.diam (geometry.footprint boundary cell) ≤ 2 * radius :=
  Metric.diam_le_of_forall_dist_le (mul_nonneg zero_le_two bound.nonneg)
    (fun _ hx _ hy => dist_le_twice_radius bound hx hy)

namespace CoverChoice

variable {target : Set Point} {cells : Set Cell}

/-- A uniform radius for the selected footprints bounds reconstruction error
at every target point, for any certified choice of cell. -/
theorem dist_to_representative_le (choice : CoverChoice geometry boundary target cells)
    (bounds : ∀ c ∈ cells, RadiusBound geometry boundary c radius) (x : target) :
    dist x.val (choice.representative x) ≤ radius :=
  (bounds (choice.cell x) (choice.cell_mem x)).dist_le (choice.point_mem x)

/-- A reference-to-model error and the cover reconstruction error add in the
same pseudometric. The model maps all inputs into the covered target. -/
theorem dist_to_representative_le_add_model_error
    (choice : CoverChoice geometry boundary target cells)
    (bounds : ∀ c ∈ cells, RadiusBound geometry boundary c radius)
    {Input : Type*} {reference : Input → Point} {model : Input → target} {modelError : ℝ}
    (error : ∀ i, dist (reference i) (model i).val ≤ modelError) (i : Input) :
    dist (reference i) (choice.representative (model i)) ≤ modelError + radius :=
  (dist_triangle _ (model i).val _).trans
    (add_le_add (error i) (choice.dist_to_representative_le bounds (model i)))

end CoverChoice

end Silmaril.Science.Geodesy.CellCover
