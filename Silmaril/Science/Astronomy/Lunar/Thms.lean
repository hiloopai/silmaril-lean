module

public import Silmaril.Science.Astronomy.Lunar.Defs
import Silmaril.Proofs.Science.Astronomy.Lunar.Errors

/-! # Conditional error bounds for lunar geometry -/

public section

namespace Silmaril.Science.Astronomy.Lunar

/-- An error at the model epoch and a displacement bound between epochs add
in the vector norm. -/
theorem vector_error_of_time {reference atModelTime approx : Vec3}
    {truncation rate dayOffset : ℝ}
    (htruncation : ‖approx - atModelTime‖ ≤ truncation)
    (hdrift : ‖atModelTime - reference‖ ≤ rate * |dayOffset|) :
    ‖approx - reference‖ ≤ timeError truncation rate dayOffset :=
  Proofs.Science.Astronomy.Lunar.vector_error_of_time htruncation hdrift

variable {frame : Frame} {scale approxScale : Scale}
  {epoch atModelEpoch : Epoch scale} {approxEpoch : Epoch approxScale}
  {reference : Positions frame epoch} {atModelTime : Positions frame atModelEpoch}
  {approx : Positions frame approxEpoch}

/-- Absolute position bounds control phase angle in radians, including near
conjunction and opposition, provided both Moon-centered rays exist in each
snapshot. -/
theorem phaseAngle_error {error : Body → ℝ}
    (hrE : reference.moonToEarth ≠ 0) (hrS : reference.moonToSun ≠ 0)
    (haE : approx.moonToEarth ≠ 0) (haS : approx.moonToSun ≠ 0)
    (h : ∀ body, ‖approx.position body - reference.position body‖ ≤ error body) :
    |phaseAngle approx - phaseAngle reference| ≤ Real.pi * phaseRayError reference error :=
  Proofs.Science.Astronomy.Lunar.phaseAngle_error hrE hrS haE haS h

/-- Compose a truncation bound at the model epoch with a displacement bound
over the epoch offset on a common scale. If the axes depend on the epoch,
the displacement bound includes their change. -/
theorem phaseAngle_error_of_time {truncation rate : Body → ℝ}
    (hrE : reference.moonToEarth ≠ 0) (hrS : reference.moonToSun ≠ 0)
    (haE : approx.moonToEarth ≠ 0) (haS : approx.moonToSun ≠ 0)
    (htruncation : ∀ body, ‖approx.position body - atModelTime.position body‖ ≤ truncation body)
    (hdrift : ∀ body, ‖atModelTime.position body - reference.position body‖ ≤
      rate body * |atModelEpoch.days - epoch.days|) :
    |phaseAngle approx - phaseAngle reference| ≤ Real.pi * phaseRayError reference
      (fun body => timeError (truncation body) (rate body) (atModelEpoch.days - epoch.days)) :=
  Proofs.Science.Astronomy.Lunar.phaseAngle_error_of_time hrE hrS haE haS htruncation hdrift

/-- An angular error bound in radians implies a fraction error at most half
that bound. -/
theorem illuminatedFraction_error {bound : ℝ}
    (h : |phaseAngle approx - phaseAngle reference| ≤ bound) :
    |illuminatedFraction approx - illuminatedFraction reference| ≤ bound / 2 :=
  Proofs.Science.Astronomy.Lunar.illuminatedFraction_error h

end Silmaril.Science.Astronomy.Lunar
