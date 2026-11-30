module

public import Silmaril.Formats.Sqlite.Geopoly.Defs
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Instances.Real.Lemmas
import Silmaril.Proofs.Formats.Sqlite.Geopoly.Triangle

/-! # Exact triangle support and bounding-box candidates -/

public section

namespace Silmaril.Formats.Sqlite.Geopoly

theorem Bounds.containsInterior_of_isOpen {box : Bounds} {s : Set Point} (hs : IsOpen s)
    (hbox : ∀ ⦃p⦄, p ∈ s → box.contains p) {p : Point} (hp : p ∈ s) :
    box.containsInterior p :=
  Proofs.Formats.Sqlite.Geopoly.containsInterior_of_isOpen hs hbox hp

theorem Triangle.weights_affine (t : Triangle) (u v : ℝ) :
    t.weightB (t.affine u v) = u ∧ t.weightC (t.affine u v) = v :=
  Proofs.Formats.Sqlite.Geopoly.weights_affine t u v

theorem Triangle.affine_weights (t : Triangle) (p : Point) :
    t.affine (t.weightB p) (t.weightC p) = p :=
  Proofs.Formats.Sqlite.Geopoly.affine_weights t p

theorem Triangle.positive_area (t : Triangle) : 0 < t.area :=
  Proofs.Formats.Sqlite.Geopoly.positive_area t

theorem Triangle.interior_eq_interior_support (t : Triangle) :
    t.interior = _root_.interior t.support :=
  Proofs.Formats.Sqlite.Geopoly.interior_eq_interior_support t

theorem Triangle.boundary_eq_frontier (t : Triangle) : t.boundary = frontier t.support :=
  Proofs.Formats.Sqlite.Geopoly.boundary_eq_frontier t

theorem Triangle.boundary_eq_segments (t : Triangle) :
    t.boundary = segment t.a t.b ∪ segment t.a t.c ∪ segment t.b t.c :=
  Proofs.Formats.Sqlite.Geopoly.boundary_eq_segments t

theorem Triangle.support_in_bbox (t : Triangle) {p : Point} (h : p ∈ t.support) :
    t.bbox.contains p :=
  Proofs.Formats.Sqlite.Geopoly.support_in_bbox t h

theorem Triangle.interior_in_bbox (t : Triangle) {p : Point} (h : p ∈ t.interior) :
    t.bbox.containsInterior p :=
  Proofs.Formats.Sqlite.Geopoly.interior_in_bbox t h

theorem Triangle.intersects_bbox {a b : Triangle} (h : a.intersects b) :
    a.bbox.intersects b.bbox :=
  Proofs.Formats.Sqlite.Geopoly.intersects_bbox h

theorem Triangle.positiveOverlap_bbox {a b : Triangle} (h : a.positiveOverlap b) :
    a.bbox.overlaps b.bbox :=
  Proofs.Formats.Sqlite.Geopoly.positiveOverlap_bbox h

/-- Any closed axis-aligned box containing the support encloses its vertex box. -/
theorem Triangle.bbox_minimal {t : Triangle} {box : Bounds}
    (h : ∀ ⦃p⦄, p ∈ t.support → box.contains p) :
    t.bbox.enclosedBy box :=
  Proofs.Formats.Sqlite.Geopoly.bbox_minimal h

theorem Triangle.enclosedBy_bbox {inner outer : Triangle} (h : inner.enclosedBy outer) :
    inner.bbox.enclosedBy outer.bbox :=
  bbox_minimal (fun {_} hp => outer.support_in_bbox (h hp))

/-- Each weight's error must be smaller than its absolute exact value.
    This preserves the signs used to distinguish interior and exterior. -/
theorem Triangle.classification_stable {a b : Triangle} {p q : Point}
    (ha : |b.weightA q - a.weightA p| < |a.weightA p|)
    (hb : |b.weightB q - a.weightB p| < |a.weightB p|)
    (hc : |b.weightC q - a.weightC p| < |a.weightC p|) :
    (p ∈ a.support ↔ q ∈ b.support) ∧ (p ∈ a.interior ↔ q ∈ b.interior) :=
  Proofs.Formats.Sqlite.Geopoly.classification_stable ha hb hc

end Silmaril.Formats.Sqlite.Geopoly
