module

public import Silmaril.Formats.Sqlite.Geopoly.Polygon.Defs
public import Silmaril.Formats.Sqlite.Geopoly.Thms
import Silmaril.Proofs.Formats.Sqlite.Geopoly.Polygon
import Silmaril.Proofs.Formats.Sqlite.Geopoly.Triangle

/-! # Bounding-box filtering for simple polygons -/

public section

namespace Silmaril.Formats.Sqlite.Geopoly

variable {n m : Nat}

theorem Ring.vertex_in_bbox (r : Ring n) (i : Fin (n + 3)) : r.bbox.contains (r.vertex i) :=
  Proofs.Formats.Sqlite.Geopoly.vertex_in_bbox r i

theorem Ring.hull_in_bbox (r : Ring n) {x : Point} (h : x ∈ r.hull) : r.bbox.contains x :=
  Proofs.Formats.Sqlite.Geopoly.hull_in_bbox r h

theorem SimplePolygon.vertex_mem_support (p : SimplePolygon n) (i : Fin (n + 3)) :
    p.ring.vertex i ∈ p.support :=
  Proofs.Formats.Sqlite.Geopoly.vertex_mem_support p i

theorem SimplePolygon.support_in_bbox (p : SimplePolygon n) {x : Point} (h : x ∈ p.support) :
    p.bbox.contains x :=
  p.ring.hull_in_bbox (p.support_subset_hull h)

theorem SimplePolygon.interior_in_bbox (p : SimplePolygon n) {x : Point} (h : x ∈ p.interior) :
    p.bbox.containsInterior x :=
  Bounds.containsInterior_of_isOpen isOpen_interior
    (fun {_} hx => p.support_in_bbox (interior_subset hx)) h

theorem SimplePolygon.bbox_minimal (p : SimplePolygon n) (box : Bounds)
    (h : ∀ ⦃x⦄, x ∈ p.support → box.contains x) : p.bbox.enclosedBy box :=
  Proofs.Formats.Sqlite.Geopoly.polygon_bbox_minimal p box h

theorem SimplePolygon.enclosedBy_bbox {p : SimplePolygon n} {q : SimplePolygon m}
    (h : p.enclosedBy q) : p.bbox.enclosedBy q.bbox :=
  p.bbox_minimal _ (fun {_} hx => q.support_in_bbox (h hx))

theorem SimplePolygon.intersects_bbox {p : SimplePolygon n} {q : SimplePolygon m}
    (h : p.intersects q) : p.bbox.intersects q.bbox :=
  Proofs.Formats.Sqlite.Geopoly.polygon_intersects_bbox h

theorem SimplePolygon.positiveOverlap_bbox {p : SimplePolygon n} {q : SimplePolygon m}
    (h : p.positiveOverlap q) : p.bbox.overlaps q.bbox :=
  Proofs.Formats.Sqlite.Geopoly.polygon_positiveOverlap_bbox h

/-- All nondegenerate triangles realize the simple polygon contract. -/
def Triangle.toPolygon (t : Triangle) : SimplePolygon 0 where
  ring := t.toRing
  simple := Proofs.Formats.Sqlite.Geopoly.triangle_ring_simple t
  support := t.support
  support_closed := Proofs.Formats.Sqlite.Geopoly.isClosed_support t
  interior_nonempty := Proofs.Formats.Sqlite.Geopoly.triangle_interior_nonempty t
  frontier_eq_trace := Proofs.Formats.Sqlite.Geopoly.triangle_frontier_eq_trace t
  support_subset_hull := Proofs.Formats.Sqlite.Geopoly.triangle_support_subset_hull t

@[simp] theorem Triangle.toPolygon_support (t : Triangle) : t.toPolygon.support = t.support := by
  unfold Triangle.toPolygon
  rfl

@[simp] theorem Triangle.toPolygon_interior (t : Triangle) : t.toPolygon.interior = t.interior := by
  rw [SimplePolygon.interior, t.toPolygon_support, t.interior_eq_interior_support]

end Silmaril.Formats.Sqlite.Geopoly
