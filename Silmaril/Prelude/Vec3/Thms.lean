module

public import Silmaril.Prelude.Vec3.Defs

public section

namespace Silmaril.Vec3

variable {R : Type*}

@[simp] theorem mk_apply_zero (x y z : R) : mk x y z 0 = x := rfl
@[simp] theorem mk_apply_one (x y z : R) : mk x y z 1 = y := rfl
@[simp] theorem mk_apply_two (x y z : R) : mk x y z 2 = z := rfl

@[simp] theorem mk_xyz (v : Vec3 R) : mk v.x v.y v.z = v := by
  funext i
  fin_cases i <;> rfl

theorem dot_eq [AddCommMonoid R] [Mul R] (u v : Vec3 R) :
    dot u v = u.x * v.x + u.y * v.y + u.z * v.z :=
  Matrix.vec3_dotProduct u v

theorem cross_eq [CommRing R] (u v : Vec3 R) :
    cross u v = mk (u.y * v.z - u.z * v.y) (u.z * v.x - u.x * v.z) (u.x * v.y - u.y * v.x) :=
  rfl

@[simp] theorem dot_left_cross [CommRing R] (u v : Vec3 R) : dot u (cross u v) = 0 :=
  dot_self_cross u v

@[simp] theorem dot_right_cross [CommRing R] (u v : Vec3 R) : dot v (cross u v) = 0 :=
  dot_cross_self u v

end Silmaril.Vec3
