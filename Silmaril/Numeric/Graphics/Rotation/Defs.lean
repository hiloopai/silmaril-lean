module

public import Silmaril.Numeric.Graphics.Shader.Defs
public import Mathlib.Algebra.Quaternion

/-! # Hamilton quaternions acting on column vectors

`Quaternion.equivTuple R` uses (w, x, y, z). The active right-handed
action applies q on the left and its conjugate on the right.
-/

@[expose] public section

namespace Silmaril.Numeric.Graphics.Rotation

variable {R : Type*} [CommRing R]

def embed (v : Vec3 R) : Quaternion R := ⟨0, v 0, v 1, v 2⟩

def vector (q : Quaternion R) : Vec3 R := Vec3.mk q.imI q.imJ q.imK

/-- Homogeneous quadratic action. It is a rotation when the squared norm is one. -/
def act (q : Quaternion R) (v : Vec3 R) : Vec3 R :=
  vector (q * embed v * star q)

/-- Columns are the images of the three coordinate axes. -/
def toMat3 (q : Quaternion R) : Shader.Mat3 R :=
  fun j => act q (Shader.diagonal (c := 3) 1 j)

/-- Reject non-unit inputs instead of silently scaling the vector. -/
def rotate? [DecidableEq R] (q : Quaternion R) (v : Vec3 R) : Option (Vec3 R) :=
  if Quaternion.normSq q = 1 then some (act q v) else none

/-- Avoid the totalized division-ring inverse at zero. -/
def inverse? {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : Quaternion K) : Option (Quaternion K) :=
  if Quaternion.normSq q = 0 then none else some q⁻¹

end Silmaril.Numeric.Graphics.Rotation
