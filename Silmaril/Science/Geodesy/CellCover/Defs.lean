module

public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Cell geometry and covers for spatial indexing -/

@[expose] public section

namespace Silmaril.Science.Geodesy.CellCover

/-- A footprint uses either assigned ownership or the closed geometric cell. -/
inductive Boundary where
  | owned
  | closed

/-- The two footprints of a cell and its chosen representative. Ownership is a
subset of the closed footprint. A representative can be a grid center or any
point used for reconstruction. -/
structure CellGeometry (Cell Point : Type*) [TopologicalSpace Point] where
  owned : Cell → Set Point
  closed : Cell → Set Point
  owned_subset_closed : ∀ c, owned c ⊆ closed c
  isClosed : ∀ c, IsClosed (closed c)
  representative : Cell → Point

variable {Cell Point : Type*} [TopologicalSpace Point]

/-- Interpret a cell using the specified boundary convention. -/
def CellGeometry.footprint (geometry : CellGeometry Cell Point) : Boundary → Cell → Set Point
  | .owned => geometry.owned
  | .closed => geometry.closed

/-- Ownership is pairwise disjoint within a specified family, for example all
cells at one resolution. -/
def CellGeometry.OwnedDisjoint (geometry : CellGeometry Cell Point) (cells : Set Cell) : Prop :=
  cells.PairwiseDisjoint geometry.owned

/-- Geometric nesting means inclusion of the child's chosen footprint in the
parent's chosen footprint. -/
def CellGeometry.Nested (geometry : CellGeometry Cell Point) (boundary : Boundary)
    (parent child : Cell) : Prop :=
  geometry.footprint boundary child ⊆ geometry.footprint boundary parent

/-- An explicit compatibility condition for a logical ancestor relation, with
ancestors as the first argument. -/
def CellGeometry.HierarchyRespectsNesting (geometry : CellGeometry Cell Point) (boundary : Boundary)
    (ancestor : Cell → Cell → Prop) : Prop :=
  ∀ ⦃parent child⦄, ancestor parent child → geometry.Nested boundary parent child

/-- Every target point belongs to the chosen footprint of some selected cell. -/
def Covers (geometry : CellGeometry Cell Point) (boundary : Boundary)
    (target : Set Point) (cells : Set Cell) : Prop :=
  ∀ ⦃x⦄, x ∈ target → ∃ c ∈ cells, x ∈ geometry.footprint boundary c

/-- A choice of a containing cell from the selected family for each target
point. At a shared boundary several choices can satisfy the same cover. -/
structure CoverChoice (geometry : CellGeometry Cell Point) (boundary : Boundary)
    (target : Set Point) (cells : Set Cell) where
  cell : target → Cell
  cell_mem : ∀ x, cell x ∈ cells
  point_mem : ∀ x : target, x.val ∈ geometry.footprint boundary (cell x)

namespace CoverChoice

variable {geometry : CellGeometry Cell Point} {boundary : Boundary} {target : Set Point}
  {cells : Set Cell}

/-- Choose a containing cell from a cover by classical choice. An adapter can
supply its indexing function directly to specify the choice at boundaries. -/
noncomputable def ofCovers (cover : Covers geometry boundary target cells) :
    CoverChoice geometry boundary target cells where
  cell x := Classical.choose (cover x.property)
  cell_mem x := (Classical.choose_spec (cover x.property)).1
  point_mem x := (Classical.choose_spec (cover x.property)).2

/-- Replace a target point with the representative of its chosen cell. -/
def representative (choice : CoverChoice geometry boundary target cells) (x : target) : Point :=
  geometry.representative (choice.cell x)

end CoverChoice

/-- An upper bound on all distances from a footprint to its representative. -/
structure RadiusBound {Cell Point : Type*} [PseudoMetricSpace Point]
    (geometry : CellGeometry Cell Point) (boundary : Boundary) (cell : Cell) (radius : ℝ) : Prop where
  nonneg : 0 ≤ radius
  dist_le : ∀ ⦃x⦄, x ∈ geometry.footprint boundary cell →
    dist x (geometry.representative cell) ≤ radius

end Silmaril.Science.Geodesy.CellCover
