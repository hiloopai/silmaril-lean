module

public import Silmaril.Numeric.Approx.Ball.Defs
import Mathlib.Tactic.Abel

/-! Product enclosure without commutativity of multiplication. -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Ball

open Silmaril.Numeric.Approx

theorem mul_mem {X : Type*} [NonUnitalSeminormedRing X] {a b : Ball X ℝ} {x y : X}
    (hx : x ∈ a.points dist) (hy : y ∈ b.points dist) :
    x * y ∈ (a.mul b).points dist := by
  change dist x a.center ≤ a.radius at hx
  change dist y b.center ≤ b.radius at hy
  change dist (x * y) (a.center * b.center) ≤
    Ball.mulRadius ‖a.center‖ ‖b.center‖ a.radius b.radius
  rw [dist_eq_norm] at hx hy ⊢
  have hy' : ‖y‖ ≤ ‖b.center‖ + b.radius := calc
    ‖y‖ = ‖b.center + (y - b.center)‖ := by rw [add_sub_cancel]
    _ ≤ ‖b.center‖ + ‖y - b.center‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl hy
  have he : x * y - a.center * b.center =
      a.center * (y - b.center) + (x - a.center) * y := by
    rw [mul_sub, sub_mul]
    abel
  rw [he]
  calc
    _ ≤ ‖a.center * (y - b.center)‖ + ‖(x - a.center) * y‖ := norm_add_le _ _
    _ ≤ ‖a.center‖ * b.radius + a.radius * (‖b.center‖ + b.radius) :=
      add_le_add (norm_mul_le_of_le le_rfl hy) (norm_mul_le_of_le hx hy')
    _ = _ := by rw [Ball.mulRadius, mul_add, add_assoc]

end Silmaril.Proofs.Numeric.Approx.Ball
