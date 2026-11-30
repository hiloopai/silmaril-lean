module

public import Silmaril.Science.Astronomy.Foundation.Defs
import Silmaril.Proofs.Science.Astronomy.Foundation

/-! # Coordinate, angular and vector error laws for shared astronomy inputs -/

public section

namespace Silmaril.Science.Astronomy

/-- Date differences on one scale convert from seconds to days exactly. -/
theorem epoch_days_sub_ofSecondsSince1970 (scale : Scale) (a b : ℝ) :
    (Epoch.ofSecondsSince1970 scale a).days - (Epoch.ofSecondsSince1970 scale b).days =
      (a - b) / 86400 := by
  rw [Epoch.ofSecondsSince1970, Epoch.ofSecondsSince1970, ← sub_div, sub_sub_sub_cancel_right]

/-- Geocentric lookup differences the two states when both lookups succeed. -/
theorem Ephemeris.geocentricPosition_eq_some {ephemeris : Ephemeris} {body : Body}
    {epoch : Epoch .tdb} {target earth : State}
    (ht : ephemeris.state? body epoch = some target) (he : ephemeris.state? .earth epoch = some earth) :
    ephemeris.geocentricPosition? body epoch = some (relativePosition target earth) := by
  simp [Ephemeris.geocentricPosition?, ht, he]

/-- A wrapped angle is strictly above `-π` and at most `π`. -/
theorem wrapSigned_mem (angle : ℝ) : wrapSigned angle ∈ Set.Ioc (-Real.pi) Real.pi :=
  Proofs.Science.Astronomy.Foundation.wrapSigned_mem angle

/-- Wrapping fixes an angle already on the chosen branch. -/
theorem wrapSigned_of_mem {angle : ℝ} (h : angle ∈ Set.Ioc (-Real.pi) Real.pi) :
    wrapSigned angle = angle :=
  Proofs.Science.Astronomy.Foundation.wrapSigned_of_mem h

/-- Adding any integer number of turns leaves the representative unchanged. -/
theorem wrapSigned_add_turns (angle : ℝ) (turns : ℤ) :
    wrapSigned (angle + turns • (2 * Real.pi)) = wrapSigned angle :=
  toIocMod_add_zsmul Real.two_pi_pos (-Real.pi) angle turns

/-- The angular distance is bounded by the difference of any two representatives. -/
theorem angleDistance_le_abs_sub (a b : ℝ) : angleDistance a b ≤ |a - b| :=
  Proofs.Science.Astronomy.Foundation.angleDistance_le_abs_sub a b

/-- Angular error bounds compose across an intermediate angle, including across the branch cut. -/
theorem angleDistance_triangle (a b c : ℝ) :
    angleDistance a c ≤ angleDistance a b + angleDistance b c :=
  Proofs.Science.Astronomy.Foundation.angleDistance_triangle a b c

/-- A difference of positions has error bounded by the sum of the two position errors. -/
theorem relativePosition_error_le (target observer targetApprox observerApprox : State)
    {targetError observerError : ℝ}
    (ht : ‖targetApprox.position - target.position‖ ≤ targetError)
    (ho : ‖observerApprox.position - observer.position‖ ≤ observerError) :
    ‖relativePosition targetApprox observerApprox - relativePosition target observer‖ ≤
      targetError + observerError :=
  Proofs.Science.Astronomy.Foundation.relativePosition_error_le target observer
    targetApprox observerApprox ht ho

/-- Holding the reference input fixed isolates the transform discrepancy.
The approximate transform preserves the norm of the input error. -/
theorem transform_error_le (reference approx : Vec3 ≃ₗᵢ[ℝ] Vec3)
    (input inputApprox : Vec3) {transformError : ℝ}
    (h : ‖approx input - reference input‖ ≤ transformError) :
    ‖approx inputApprox - reference input‖ ≤ ‖inputApprox - input‖ + transformError :=
  Proofs.Science.Astronomy.Foundation.transform_error_le reference approx input inputApprox h

end Silmaril.Science.Astronomy
