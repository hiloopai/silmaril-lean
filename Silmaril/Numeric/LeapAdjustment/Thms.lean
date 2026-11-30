module

public import Silmaril.Numeric.LeapAdjustment.Defs
import Silmaril.Numeric.UnixClock.Thms
import Silmaril.Proofs.Numeric.LeapAdjustment.History
import Silmaril.Proofs.Numeric.LeapAdjustment.Smear

/-! # Leap history, smear and policy laws -/

public section

namespace Silmaril.Numeric.LeapAdjustment

open UnixClock Set
open scoped ContDiff ENNReal

/-- The baseline alone locates the first covered midnight on the TAI axis. -/
theorem History.startTAI_eq (h : History) :
    h.startTAI = h.firstDay * 86400 + h.schedule.baseline :=
  Proofs.Numeric.LeapAdjustment.startTAI_eq h

/-- Every history has a nonempty physical validity interval. -/
theorem History.startTAI_lt_endTAI (h : History) : h.startTAI < h.endTAI :=
  h.schedule.midnight_strictMono h.nonempty

/-- Physical and civil support describe the same half-open portion of the schedule. -/
theorem History.mem_domain_iff (h : History) (t : ℝ) :
    t ∈ h.domain ↔ h.supportsDay (h.schedule.dayAt t) :=
  Proofs.Numeric.LeapAdjustment.mem_domain_iff h t

/-- Each signed adjustment is exactly the change in cumulative offset at its midnight. -/
theorem offset_succ_eq (s : Schedule) (d : Int) :
    s.offset (d + 1) - s.offset d = s.adjustment (d + 1) :=
  Proofs.Numeric.LeapAdjustment.offset_succ_eq s d

/-- Zero adjustments identify exactly the days absent from the transition set. -/
theorem adjustment_eq_zero_iff (s : Schedule) (d : Int) :
    s.adjustment d = 0 ↔ d ∉ s.transitions :=
  Proofs.Numeric.LeapAdjustment.adjustment_eq_zero_iff s d

/-- The represented adjustments determine the sharp map. -/
theorem sharp_eq_of_sameAdjustments {s r : Schedule} (h : SameAdjustments s r) :
    s.sharp = r.sharp :=
  Proofs.Numeric.LeapAdjustment.sharp_eq_of_sameAdjustments h

/-- C 72 extends the physical support of C 71. -/
theorem c71_domain_subset_c72 : iersC71.domain ⊆ iersC72.domain :=
  Proofs.Numeric.LeapAdjustment.c71_domain_subset_c72

/-- C 72 keeps the sharp readings of C 71 on the earlier support. -/
theorem c71_sharp_agrees_c72 (t : iersC71.domain) :
    iersC71.sharp.forward t =
      iersC72.sharp.forward ⟨t.val, c71_domain_subset_c72 t.property⟩ := rfl

/-- C 72's support is the original UnixClock historical domain. -/
theorem c72_domain : iersC72.domain = iersDomain := rfl

/-- The 2016 insertion is the most recent positive adjustment in the C 71 table. -/
theorem c71_lastInsertion : LastInsertion iersC71.schedule c71LastInsertionDay :=
  Proofs.Numeric.LeapAdjustment.c71_lastInsertion

/-- A candidate that agrees through an observed insertion preserves it as the
    last insertion if the candidate has no later positive adjustments. -/
theorem lastInsertion_of_agreesThrough {s r : Schedule} {day : Int}
    (hr : LastInsertion r day) (hknown : AgreesThrough s r day)
    (hfuture : ∀ d > day, s.adjustment d ≠ 1) : LastInsertion s day :=
  Proofs.Numeric.LeapAdjustment.lastInsertion_of_agreesThrough hr hknown hfuture

/-- A candidate has the same represented schedule as C 71 exactly when it
    preserves the known prefix and has no adjustments after the last listed row. -/
theorem sameAdjustments_c71_iff (s : Schedule) :
    SameAdjustments s iersC71.schedule ↔
      AgreesThrough s iersC71.schedule c71LastInsertionDay ∧
      NoAdjustmentsFrom s (c71LastInsertionDay + 1) :=
  Proofs.Numeric.LeapAdjustment.sameAdjustments_c71_iff s

/-- The later hourly tolerance alone is compatible with an adjustment of either
    sign, even with a continuous reference reading in this model. -/
theorem unit_adjustment_within_hour (day : Int) (sign : Leap) :
    ∃ s : Schedule, s.adjustment day = sign.seconds ∧
      WithinTolerance LaterResolution5.tolerance univ (fun t => t - s.sharp t) :=
  Proofs.Numeric.LeapAdjustment.unit_adjustment_within_hour day sign

/-- The selected smooth ramp is smooth across both endpoints. -/
theorem smoothRamp_contDiff {edge left right : ℝ} (hlt : left < right)
    (hl : left ≤ edge) (hr : edge ≤ right) :
    ContDiff ℝ ∞ (smoothRamp hlt hl hr).value :=
  Proofs.Numeric.LeapAdjustment.smoothRamp_contDiff hlt hl hr

/-- Summing signed smooth corrections gives a smooth clock, including with overlap. -/
theorem smoothSmear_contDiff (s : Schedule) (before after : Int → ℝ)
    (hb : ∀ d, 0 ≤ before d) (ha : ∀ d, 0 ≤ after d)
    (hw : ∀ d, 0 < before d + after d) :
    ContDiff ℝ ∞ (s.smear (smoothRamps s before after hb ha hw)) :=
  Proofs.Numeric.LeapAdjustment.smoothSmear_contDiff s before after hb ha hw

/-- With disjoint windows, the smooth profile is within one nominal second of
    the sharp projection over the history's entire support. -/
theorem smoothSmear_worstError_le_one (h : History) (before after : Int → ℝ)
    (hb : ∀ d, 0 ≤ before d) (ha : ∀ d, 0 ≤ after d)
    (hw : ∀ d, 0 < before d + after d)
    (hsep : ∀ d ∈ h.schedule.transitions, ∀ e ∈ h.schedule.transitions, d ≠ e →
      Disjoint (h.schedule.linearRamps before after hb ha hw d).window
        (h.schedule.linearRamps before after hb ha hw e).window) :
    (h.smear (smoothRamps h.schedule before after hb ha hw)).worstError h.sharp ≤ 1 :=
  Proofs.Numeric.LeapAdjustment.smoothSmear_worstError_le_one h before after hb ha hw hsep

end Silmaril.Numeric.LeapAdjustment
