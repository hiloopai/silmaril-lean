module

public import Silmaril.Formats.Sqlite.Geopoly.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Simple cyclic rings and filled polygons over the real plane -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Geopoly

noncomputable section

/-- A cyclic sequence of `n + 3` vertices. The closing edge is implicit. -/
structure Ring (n : Nat) where
  vertex : Fin (n + 3) → Point

/-- The cyclic ring of an exact triangle. -/
def Triangle.toRing (t : Triangle) : Ring 0 := ⟨![t.a, t.b, t.c]⟩

variable {n m : Nat}

def Ring.next (i : Fin (n + 3)) : Fin (n + 3) := i + 1

def Ring.edge (r : Ring n) (i : Fin (n + 3)) : Set Point :=
  segment (r.vertex i) (r.vertex (Ring.next i))

def Ring.endpoints (r : Ring n) (i : Fin (n + 3)) : Set Point :=
  {r.vertex i, r.vertex (Ring.next i)}

/-- Distinct vertices and exactly the common endpoints as intersections
    between distinct edges. Consecutive collinear edges are permitted when
    they share just their joint endpoint. -/
def Ring.IsSimple (r : Ring n) : Prop :=
  Function.Injective r.vertex ∧
  ∀ ⦃i j⦄, i ≠ j → r.edge i ∩ r.edge j = r.endpoints i ∩ r.endpoints j

def Ring.trace (r : Ring n) : Set Point := ⋃ i, r.edge i

def Ring.hull (r : Ring n) : Set Point := convexHull ℝ (Set.range r.vertex)

def Ring.coordinateValues (r : Ring n) (coordinate : Point → ℝ) : Finset ℝ :=
  Finset.univ.image (coordinate ∘ r.vertex)

theorem Ring.coordinateValues_nonempty (r : Ring n) (coordinate : Point → ℝ) :
    (r.coordinateValues coordinate).Nonempty :=
  ⟨coordinate (r.vertex 0), Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩

/-- The coordinate extrema of the finite vertex sequence. -/
def Ring.bbox (r : Ring n) : Bounds :=
  let xs := r.coordinateValues Prod.fst
  let ys := r.coordinateValues Prod.snd
  let hx := r.coordinateValues_nonempty Prod.fst
  let hy := r.coordinateValues_nonempty Prod.snd
  ⟨xs.min' hx, xs.max' hx, ys.min' hy, ys.max' hy⟩

/-- A simple ring with an explicitly supplied filled support. The fill is
    closed, has nonempty interior, has the ring as its frontier, and lies
    in the vertex hull. -/
structure SimplePolygon (n : Nat) where
  ring : Ring n
  simple : ring.IsSimple
  support : Set Point
  support_closed : IsClosed support
  interior_nonempty : (interior support).Nonempty
  frontier_eq_trace : frontier support = ring.trace
  support_subset_hull : support ⊆ ring.hull

def SimplePolygon.interior (p : SimplePolygon n) : Set Point := _root_.interior p.support

def SimplePolygon.boundary (p : SimplePolygon n) : Set Point := p.ring.trace

def SimplePolygon.exterior (p : SimplePolygon n) : Set Point := p.supportᶜ

def SimplePolygon.bbox (p : SimplePolygon n) : Bounds := p.ring.bbox

/-- Closed support contact, including boundary contact. -/
def SimplePolygon.intersects (p : SimplePolygon n) (q : SimplePolygon m) : Prop :=
  ∃ x, x ∈ p.support ∧ x ∈ q.support

def SimplePolygon.positiveOverlap (p : SimplePolygon n) (q : SimplePolygon m) : Prop :=
  ∃ x, x ∈ p.interior ∧ x ∈ q.interior

def SimplePolygon.enclosedBy (p : SimplePolygon n) (q : SimplePolygon m) : Prop :=
  p.support ⊆ q.support

end

end Silmaril.Formats.Sqlite.Geopoly
