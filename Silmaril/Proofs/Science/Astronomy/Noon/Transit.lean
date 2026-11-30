module

public import Silmaril.Science.Astronomy.Noon.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

namespace Silmaril.Proofs.Science.Astronomy.Noon

open Silmaril.Science.Astronomy.Noon

public theorem signedDifference_decompose (day : DayAssociation)
    (civil : CivilCandidate day.civilTarget) (model : SolarModel) (event : ℝ) :
    signedDifference civil event = day.mismatch civil.offset +
      model.ut1Correction event + model.eot event - model.residual day event := by
  unfold signedDifference DayAssociation.mismatch SolarModel.residual SolarModel.phase
    DayAssociation.solarTarget
  linarith [civil.wall_eq]

public theorem signedDifference_frozen (day : DayAssociation)
    (civil : CivilCandidate day.civilTarget) (model : SolarModel) (sample : ℝ) :
    signedDifference civil (model.frozenNoon day sample) =
      day.mismatch civil.offset + model.ut1Correction sample + model.eot sample := by
  unfold signedDifference SolarModel.frozenNoon DayAssociation.mismatch DayAssociation.solarTarget
  linarith [civil.wall_eq]

public theorem frozen_error_decompose (model : SolarModel) (day : DayAssociation) (event sample : ℝ) :
    model.frozenNoon day sample - event =
      (model.ut1Correction event - model.ut1Correction sample) +
        (model.eot event - model.eot sample) - model.residual day event := by
  unfold SolarModel.frozenNoon SolarModel.residual SolarModel.phase
  ring

public theorem frozen_error_le (model : SolarModel) (day : DayAssociation)
    (event sample u e r : ℝ)
    (hu : |model.ut1Correction event - model.ut1Correction sample| ≤ u)
    (he : |model.eot event - model.eot sample| ≤ e)
    (hr : |model.residual day event| ≤ r) :
    |model.frozenNoon day sample - event| ≤ u + e + r := by
  rw [frozen_error_decompose, sub_eq_add_neg]
  calc
    _ ≤ |model.ut1Correction event - model.ut1Correction sample| +
          |model.eot event - model.eot sample| + |-model.residual day event| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ u + e + r := add_le_add (add_le_add hu he) (by simpa only [abs_neg] using hr)

public theorem signedDifference_abs_le (day : DayAssociation)
    (civil : CivilCandidate day.civilTarget) (model : SolarModel) (event m u e r : ℝ)
    (hm : |day.mismatch civil.offset| ≤ m) (hu : |model.ut1Correction event| ≤ u)
    (he : |model.eot event| ≤ e) (hr : |model.residual day event| ≤ r) :
    |signedDifference civil event| ≤ m + u + e + r := by
  rw [signedDifference_decompose, sub_eq_add_neg]
  calc
    _ ≤ |day.mismatch civil.offset + model.ut1Correction event + model.eot event| +
          |-model.residual day event| := abs_add_le _ _
    _ ≤ |day.mismatch civil.offset + model.ut1Correction event| + |model.eot event| + r :=
      add_le_add (abs_add_le _ _) (by simpa only [abs_neg] using hr)
    _ ≤ m + u + e + r :=
      add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add hm hu)) he) le_rfl

public theorem existsUnique_root (model : SolarModel) (day : DayAssociation) {a b : ℝ}
    (hab : a ≤ b) (hcontinuous : ContinuousOn (model.phase day) (Set.Icc a b))
    (hincreasing : StrictMonoOn (model.phase day) (Set.Icc a b))
    (hleft : model.phase day a ≤ day.solarTarget) (hright : day.solarTarget ≤ model.phase day b) :
    ∃! t, t ∈ Set.Icc a b ∧ model.residual day t = 0 := by
  obtain ⟨t, ht, hroot⟩ := intermediate_value_Icc hab hcontinuous ⟨hleft, hright⟩
  refine ⟨t, ⟨ht, sub_eq_zero.mpr hroot⟩, ?_⟩
  rintro s ⟨hs, hzero⟩
  exact hincreasing.injOn hs ht ((sub_eq_zero.mp hzero).trans hroot.symm)

public theorem residual_reindex (model : SolarModel) (day : DayAssociation) (turns : ℤ) (t : ℝ) :
    model.residual (day.reindex turns) t = model.residual day t := by
  unfold SolarModel.residual SolarModel.phase DayAssociation.solarTarget DayAssociation.reindex
    longitudeSeconds daySeconds
  push_cast
  ring

end Silmaril.Proofs.Science.Astronomy.Noon
