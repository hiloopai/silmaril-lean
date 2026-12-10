module

public import Silmaril.Numeric.Approx.Witness.IEEE
public import Silmaril.Numeric.Approx.Witness.Thms

/-! Finite error budgets for successful x87 profile operations. -/

public section

namespace Silmaril.Numeric.Approx.ErasedWitness

open Ieee754
open Witness (Finite error)

variable {u v w : X87Real} {t s : Result X87Real} {pc rc pc' rc' : BitVec 2}
variable {a b c p r ex ey ez da dm : ℝ}

theorem finite_x87_add (hx : Finite u a u.actual.out ex) (hy : Finite v b v.actual.out ey)
    (h : x87? .add pc rc u v = some t)
    (hr : toValue t.value.approx = Value.finite r) (ha : |r - (a + b)| ≤ da) :
    Finite t.value r t.value.actual.out (da + (ex + ey)) := by
  rw [actual_x87? h]
  exact hx.add hy hr (congrArg Value.finite (actual_x87? h)) ha

theorem finite_x87_mul (hy : Finite v b v.actual.out ey) (hz : Finite w c w.actual.out ez)
    (h : x87? .mul pc rc v w = some t)
    (hp : toValue t.value.approx = Value.finite p) (hm : |p - b * c| ≤ dm) :
    Finite t.value p t.value.actual.out (dm + (ey * |w.actual.out| + |b| * ez)) := by
  rw [actual_x87? h]
  exact hy.mul hz hp (congrArg Value.finite (actual_x87? h)) hm

/-- Controls can differ between the two operations. Each result includes its own flags. -/
theorem error_x87_add_mul (hx : Finite u a u.actual.out ex)
    (hy : Finite v b v.actual.out ey) (hz : Finite w c w.actual.out ez)
    (mul : x87? .mul pc rc v w = some t) (add : x87? .add pc' rc' u t.value = some s)
    (hp : toValue t.value.approx = Value.finite p) (hm : |p - b * c| ≤ dm)
    (hr : toValue s.value.approx = Value.finite r) (ha : |r - (a + p)| ≤ da) :
    error s.value ≤ ENNReal.ofReal (da + (ex + (dm + (ey * |w.actual.out| + |b| * ez)))) :=
  (finite_x87_add hx (finite_x87_mul hy hz mul hp hm) add hr ha).error_le

end Silmaril.Numeric.Approx.ErasedWitness
