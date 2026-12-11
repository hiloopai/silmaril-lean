module

public import Silmaril.Numeric.Expansion.Integration.Geometry.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Untranslated Cartesian and paraboloid rows in argument order -/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Geometry

def dist2 (p o : Point2 ℚ) : ℚ := (p.x - o.x)^2 + (p.y - o.y)^2
def dist3 (p o : Point3 ℚ) : ℚ := (p.x - o.x)^2 + (p.y - o.y)^2 + (p.z - o.z)^2

/-- Dot the right-handed normal (b - a) × (c - a) with (d - a). -/
def normalDot (a b c d : Point3 ℚ) : ℚ :=
  let t := Arithmetic.scalar ℚ
  let u := t.delta3 b a
  let v := t.delta3 c a
  let w := t.delta3 d a
  (u.y * v.z - u.z * v.y) * w.x +
    (u.z * v.x - u.x * v.z) * w.y + (u.x * v.y - u.y * v.x) * w.z

def planeRows (p : Fin 3 → Point2 ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i => ![(p i).x, (p i).y, 1]

def spaceRows (p : Fin 4 → Point3 ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun i => ![(p i).x, (p i).y, (p i).z, 1]

def circleRows (p : Fin 4 → Point2 ℚ) (o : Point2 ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun i => ![(p i).x, (p i).y, dist2 (p i) o, 1]

def sphereRows (p : Fin 5 → Point3 ℚ) (o : Point3 ℚ) : Matrix (Fin 5) (Fin 5) ℚ :=
  fun i => ![(p i).x, (p i).y, (p i).z, dist3 (p i) o, 1]

/-- Mathlib's determinant uses the signed permutation sum (`Matrix.det_apply`). -/
noncomputable def signedDet : Query ℚ → ℚ
  | .orient3d a b c d => (spaceRows ![a, b, c, d]).det
  | .incircle a b c d => (circleRows ![a, b, c, d] ⟨0, 0⟩).det
  | .insphere a b c d e => (sphereRows ![a, b, c, d, e] ⟨0, 0, 0⟩).det

end Silmaril.Numeric.Expansion.Geometry
