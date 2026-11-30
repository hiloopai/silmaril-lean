module

public import Silmaril.Science.GNSS.Corrections.Defs
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Science.GNSS.Corrections

open Silmaril.Science.GNSS
open Silmaril.Science.GNSS.Corrections

variable {Sat Clock First Second Reason : Type} {clock : Clock}

theorem abs_apply_sub_le (obs : Observation Sat clock) (adjustment : Adjustment First)
    (idealCode idealCorrection codeError correctionError : ℝ)
    (codeBound : |obs.pseudorangeMeters - idealCode| ≤ codeError)
    (correctionBound : |adjustment.meters - idealCorrection| ≤ correctionError) :
    |(adjustment.apply obs).pseudorangeMeters - (idealCode + idealCorrection)| ≤
      codeError + correctionError := by
  change |(obs.pseudorangeMeters + adjustment.meters) - (idealCode + idealCorrection)| ≤ _
  rw [show (obs.pseudorangeMeters + adjustment.meters) - (idealCode + idealCorrection) =
    (obs.pseudorangeMeters - idealCode) + (adjustment.meters - idealCorrection) by ring]
  exact (abs_add_le _ _).trans (add_le_add codeBound correctionBound)

theorem andThen_apply_of_ok {first : Stage Sat clock Reason First}
    {second : Stage Sat clock Reason Second} {obs : Observation Sat clock}
    {combined : Adjustment (First × Second)}
    (accepted : first.andThen second obs = .ok combined) :
    ∃ a b, first obs = .ok a ∧ second (a.apply obs) = .ok b ∧
      combined.source = (a.source, b.source) ∧ combined.apply obs = b.apply (a.apply obs) := by
  cases hFirst : first obs with
  | error reason => simp [Stage.andThen, hFirst, bind, Except.bind] at accepted
  | ok a =>
    cases hSecond : second (a.apply obs) with
    | error reason => simp [Stage.andThen, hFirst, hSecond, bind, Except.bind] at accepted
    | ok b =>
      have h : (⟨a.meters + b.meters, (a.source, b.source)⟩ : Adjustment (First × Second)) =
          combined := by
        simpa [Stage.andThen, hFirst, hSecond, bind, Except.bind, pure, Except.pure] using accepted
      subst combined
      exact ⟨a, b, rfl, hSecond, rfl, by simp [Adjustment.apply, add_assoc]⟩

theorem errorsWithinLimits_of_apvi {pl : EGNOS.ProtectionLevels}
    {horizontalError verticalError : ℝ}
    (admitted : EGNOS.admitsAPVI (some pl) = true)
    (horizontalBound : |horizontalError| ≤ pl.horizontalMeters)
    (verticalBound : |verticalError| ≤ pl.verticalMeters) :
    |horizontalError| < 40 ∧ |verticalError| < 50 := by
  have h : 0 ≤ pl.horizontalMeters ∧ pl.horizontalMeters < 40 ∧
      0 ≤ pl.verticalMeters ∧ pl.verticalMeters < 50 := of_decide_eq_true admitted
  exact ⟨lt_of_le_of_lt horizontalBound h.2.1, lt_of_le_of_lt verticalBound h.2.2.2⟩

end Silmaril.Proofs.Science.GNSS.Corrections
