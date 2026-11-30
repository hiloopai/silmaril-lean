module

public import Mathlib.LinearAlgebra.CrossProduct

/-! # Cartesian triples

Coordinates are indexed in x, y, z order. Arithmetic on triples is pointwise.
For `Vec3 ℝ`, `‖v‖` and `dist u v` use the function space's supremum norm
and metric. Import `Silmaril.Prelude.Geometry3.Defs` for Euclidean geometry.
-/

@[expose] public section

namespace Silmaril

/-- Three Cartesian coordinates in x, y, z order. -/
abbrev Vec3 (R : Type*) := Fin 3 → R

namespace Vec3

variable {R : Type*}

/-- Construct a triple in x, y, z order. -/
def mk (x y z : R) : Vec3 R := ![x, y, z]

abbrev x (v : Vec3 R) : R := v 0
abbrev y (v : Vec3 R) : R := v 1
abbrev z (v : Vec3 R) : R := v 2

/-- The sum of the three coordinate products. -/
abbrev dot [AddCommMonoid R] [Mul R] (u v : Vec3 R) : R := dotProduct u v

/-- The cross product in the standard right-handed coordinate order. -/
abbrev cross [CommRing R] (u v : Vec3 R) : Vec3 R := crossProduct u v

end Vec3

end Silmaril
