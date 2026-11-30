module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs

/-! # Exact planar Geopoly semantics for oriented triangles -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Geopoly

noncomputable section

abbrev Point := ℝ × ℝ

/-- Twice the oriented area of the cycle `a → b → c → a`. -/
def determinant (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- A nondegenerate three-vertex ring. Noncollinearity excludes repeated vertices
    and ensures the three sides meet only at their endpoints. -/
structure Triangle where
  a : Point
  b : Point
  c : Point
  noncollinear : determinant a b c ≠ 0

def Triangle.signedArea (t : Triangle) : ℝ := determinant t.a t.b t.c / 2

def Triangle.area (t : Triangle) : ℝ := |t.signedArea|

def Triangle.counterclockwise (t : Triangle) : Prop := 0 < t.signedArea

/-- The affine chart with origin `a` and basis `b - a, c - a`. The weights
    of `a, b, c` are `1 - u - v, u, v`, respectively. -/
def Triangle.affine (t : Triangle) (u v : ℝ) : Point :=
  (t.a.1 + u * (t.b.1 - t.a.1) + v * (t.c.1 - t.a.1),
   t.a.2 + u * (t.b.2 - t.a.2) + v * (t.c.2 - t.a.2))

def Triangle.weightB (t : Triangle) (p : Point) : ℝ :=
  determinant t.a p t.c / determinant t.a t.b t.c

def Triangle.weightC (t : Triangle) (p : Point) : ℝ :=
  determinant t.a t.b p / determinant t.a t.b t.c

def Triangle.weightA (t : Triangle) (p : Point) : ℝ := 1 - (t.weightB p + t.weightC p)

/-- The filled triangle, including its sides. -/
def Triangle.support (t : Triangle) : Set Point :=
  {p | 0 ≤ t.weightB p ∧ 0 ≤ t.weightC p ∧ t.weightB p + t.weightC p ≤ 1}

/-- The region where all three barycentric weights are strictly positive. -/
def Triangle.interior (t : Triangle) : Set Point :=
  {p | 0 < t.weightB p ∧ 0 < t.weightC p ∧ t.weightB p + t.weightC p < 1}

def Triangle.boundary (t : Triangle) : Set Point := t.support \ t.interior

def Triangle.exterior (t : Triangle) : Set Point := t.supportᶜ

/-- Winding for the oriented triangular ring, defined off its boundary. -/
def Triangle.winding (t : Triangle) (p : Point) : Option Int := by
  classical
  exact if p ∈ t.interior then
    some (if t.counterclockwise then 1 else -1)
  else if p ∈ t.support then none else some 0

def segment (a b : Point) : Set Point :=
  {p | ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
    p = (a.1 + u * (b.1 - a.1), a.2 + u * (b.2 - a.2))}

structure Bounds where
  minX : ℝ
  maxX : ℝ
  minY : ℝ
  maxY : ℝ

def Bounds.contains (box : Bounds) (p : Point) : Prop :=
  box.minX ≤ p.1 ∧ p.1 ≤ box.maxX ∧ box.minY ≤ p.2 ∧ p.2 ≤ box.maxY

def Bounds.containsInterior (box : Bounds) (p : Point) : Prop :=
  box.minX < p.1 ∧ p.1 < box.maxX ∧ box.minY < p.2 ∧ p.2 < box.maxY

/-- The coordinate extrema of the three vertices. -/
def Triangle.bbox (t : Triangle) : Bounds :=
  ⟨min t.a.1 (min t.b.1 t.c.1), max t.a.1 (max t.b.1 t.c.1),
   min t.a.2 (min t.b.2 t.c.2), max t.a.2 (max t.b.2 t.c.2)⟩

/-- Closed interval overlap on both axes. -/
def Bounds.intersects (a b : Bounds) : Prop :=
  a.minX ≤ b.maxX ∧ b.minX ≤ a.maxX ∧ a.minY ≤ b.maxY ∧ b.minY ≤ a.maxY

/-- Strict overlap tests on both axes, for boxes with positive width and height. -/
def Bounds.overlaps (a b : Bounds) : Prop :=
  a.minX < b.maxX ∧ b.minX < a.maxX ∧ a.minY < b.maxY ∧ b.minY < a.maxY

/-- Closed box enclosure, with the inner box as the first argument. -/
def Bounds.enclosedBy (inner outer : Bounds) : Prop :=
  outer.minX ≤ inner.minX ∧ inner.maxX ≤ outer.maxX ∧
  outer.minY ≤ inner.minY ∧ inner.maxY ≤ outer.maxY

/-- Overlap of the filled shapes, including boundary contact. -/
def Triangle.intersects (a b : Triangle) : Prop := ∃ p, p ∈ a.support ∧ p ∈ b.support

/-- Positive overlap, witnessed by a point in both open interiors. -/
def Triangle.positiveOverlap (a b : Triangle) : Prop := ∃ p, p ∈ a.interior ∧ p ∈ b.interior

def Triangle.enclosedBy (inner outer : Triangle) : Prop := inner.support ⊆ outer.support

end

end Silmaril.Formats.Sqlite.Geopoly
