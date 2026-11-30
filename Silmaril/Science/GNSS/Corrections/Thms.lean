module

public import Silmaril.Science.GNSS.Corrections.Defs
import Silmaril.Proofs.Science.GNSS.Corrections

@[expose] public section

namespace Silmaril.Science.GNSS.Corrections

variable {Sat Clock First Second Reason : Type} {clock : Clock}

/-- Satellite identity and emission epoch survive a code adjustment. -/
theorem Adjustment.preservesKey (adjustment : Adjustment First) (obs : Observation Sat clock) :
    (adjustment.apply obs).satellite = obs.satellite ∧
      (adjustment.apply obs).emission = obs.emission :=
  ⟨rfl, rfl⟩

/-- The corrected residual is bounded by supplied errors on the raw code and the correction.
The ideal quantities and both bounds are external to correction admission. -/
theorem abs_apply_sub_le (obs : Observation Sat clock) (adjustment : Adjustment First)
    (idealCode idealCorrection codeError correctionError : ℝ)
    (codeBound : |obs.pseudorangeMeters - idealCode| ≤ codeError)
    (correctionBound : |adjustment.meters - idealCorrection| ≤ correctionError) :
    |(adjustment.apply obs).pseudorangeMeters - (idealCode + idealCorrection)| ≤
      codeError + correctionError :=
  Proofs.Science.GNSS.Corrections.abs_apply_sub_le obs adjustment
    idealCode idealCorrection codeError correctionError codeBound correctionBound

/-- Sequential adjustments add their supplied error bounds to the raw code error. -/
theorem abs_apply_apply_sub_le (obs : Observation Sat clock) (a : Adjustment First)
    (b : Adjustment Second) (idealCode idealA idealB codeError errorA errorB : ℝ)
    (codeBound : |obs.pseudorangeMeters - idealCode| ≤ codeError)
    (boundA : |a.meters - idealA| ≤ errorA) (boundB : |b.meters - idealB| ≤ errorB) :
    |(b.apply (a.apply obs)).pseudorangeMeters - (idealCode + idealA + idealB)| ≤
      codeError + errorA + errorB :=
  abs_apply_sub_le (a.apply obs) b (idealCode + idealA) idealB (codeError + errorA) errorB
    (abs_apply_sub_le obs a idealCode idealA codeError errorA codeBound boundA) boundB

/-- Successful composition gives the sequential observation and both sources in stage order.
Use `abs_apply_apply_sub_le` to bound the resulting code error. -/
theorem Stage.andThen_apply_of_ok {first : Stage Sat clock Reason First}
    {second : Stage Sat clock Reason Second} {obs : Observation Sat clock}
    {combined : Adjustment (First × Second)}
    (accepted : first.andThen second obs = .ok combined) :
    ∃ a b, first obs = .ok a ∧ second (a.apply obs) = .ok b ∧
      combined.source = (a.source, b.source) ∧ combined.apply obs = b.apply (a.apply obs) :=
  Proofs.Science.GNSS.Corrections.andThen_apply_of_ok accepted

/-- Admitted protection levels imply errors below the APV-I limits when the caller supplies
the protection-level bounds on the actual position errors. -/
theorem EGNOS.errorsWithinLimits_of_apvi {pl : EGNOS.ProtectionLevels}
    {horizontalError verticalError : ℝ}
    (admitted : EGNOS.admitsAPVI (some pl) = true)
    (horizontalBound : |horizontalError| ≤ pl.horizontalMeters)
    (verticalBound : |verticalError| ≤ pl.verticalMeters) :
    |horizontalError| < 40 ∧ |verticalError| < 50 :=
  Proofs.Science.GNSS.Corrections.errorsWithinLimits_of_apvi admitted horizontalBound verticalBound

end Silmaril.Science.GNSS.Corrections
