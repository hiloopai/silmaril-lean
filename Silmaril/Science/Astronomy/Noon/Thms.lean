module

public import Silmaril.Science.Astronomy.Noon.Defs
import Silmaril.Proofs.Science.Astronomy.Noon.Extrema
import Silmaril.Proofs.Science.Astronomy.Noon.Transit
import Mathlib.Tactic.Linarith

/-! # Noon decompositions, root conditions and extrema on supplied supports -/

public section

namespace Silmaril.Science.Astronomy.Noon

/-- Positive EOT and UT1 corrections both make the selected solar noon earlier
    relative to civil noon. A positive event phase residual reduces the difference. -/
theorem signedDifference_decompose (day : DayAssociation)
    (civil : CivilCandidate day.civilTarget) (model : SolarModel) (event : ℝ) :
    signedDifference civil event = day.mismatch civil.offset +
      model.ut1Correction event + model.eot event - model.residual day event :=
  Proofs.Science.Astronomy.Noon.signedDifference_decompose day civil model event

theorem signedDifference_root (day : DayAssociation)
    (civil : CivilCandidate day.civilTarget) (model : SolarModel) (event : ℝ)
    (root : model.residual day event = 0) :
    signedDifference civil event = day.mismatch civil.offset + model.ut1Correction event +
      model.eot event := by
  rw [signedDifference_decompose, root, sub_zero]

theorem signedDifference_mean (day : DayAssociation) (civil : CivilCandidate day.civilTarget)
    (ut1Correction : ℝ → ℝ) (event : ℝ) (root : (SolarModel.mean ut1Correction).residual day event = 0) :
    signedDifference civil event = day.mismatch civil.offset + ut1Correction event := by
  rw [signedDifference_root day civil _ event root]
  simp [SolarModel.mean]

theorem signedDifference_frozen (day : DayAssociation)
    (civil : CivilCandidate day.civilTarget) (model : SolarModel) (sample : ℝ) :
    signedDifference civil (model.frozenNoon day sample) =
      day.mismatch civil.offset + model.ut1Correction sample + model.eot sample :=
  Proofs.Science.Astronomy.Noon.signedDifference_frozen day civil model sample

theorem frozen_error_decompose (model : SolarModel) (day : DayAssociation) (event sample : ℝ) :
    model.frozenNoon day sample - event =
      (model.ut1Correction event - model.ut1Correction sample) +
        (model.eot event - model.eot sample) - model.residual day event :=
  Proofs.Science.Astronomy.Noon.frozen_error_decompose model day event sample

/-- Variation of the corrections between the sample and event, plus the
    event residual, bounds the difference between the event and frozen noon. -/
theorem frozen_error_le (model : SolarModel) (day : DayAssociation) (event sample u e r : ℝ)
    (hu : |model.ut1Correction event - model.ut1Correction sample| ≤ u)
    (he : |model.eot event - model.eot sample| ≤ e)
    (hr : |model.residual day event| ≤ r) :
    |model.frozenNoon day sample - event| ≤ u + e + r :=
  Proofs.Science.Astronomy.Noon.frozen_error_le model day event sample u e r hu he hr

theorem signedDifference_abs_le (day : DayAssociation)
    (civil : CivilCandidate day.civilTarget) (model : SolarModel) (event m u e r : ℝ)
    (hm : |day.mismatch civil.offset| ≤ m) (hu : |model.ut1Correction event| ≤ u)
    (he : |model.eot event| ≤ e) (hr : |model.residual day event| ≤ r) :
    |signedDifference civil event| ≤ m + u + e + r :=
  Proofs.Science.Astronomy.Noon.signedDifference_abs_le day civil model event m u e r hm hu he hr

/-- The phase model has exactly one root in an explicitly bracketed interval
    on which its phase is continuous and strictly increasing. -/
theorem existsUnique_root (model : SolarModel) (day : DayAssociation) {a b : ℝ}
    (hab : a ≤ b) (hcontinuous : ContinuousOn (model.phase day) (Set.Icc a b))
    (hincreasing : StrictMonoOn (model.phase day) (Set.Icc a b))
    (hleft : model.phase day a ≤ day.solarTarget) (hright : day.solarTarget ≤ model.phase day b) :
    ∃! t, t ∈ Set.Icc a b ∧ model.residual day t = 0 :=
  Proofs.Science.Astronomy.Noon.existsUnique_root model day hab hcontinuous hincreasing hleft hright

theorem residual_reindex (model : SolarModel) (day : DayAssociation) (turns : ℤ) (t : ℝ) :
    model.residual (day.reindex turns) t = model.residual day t :=
  Proofs.Science.Astronomy.Noon.residual_reindex model day turns t

theorem circularDifference_mem (d : ℝ) :
    circularDifference d ∈ Set.Ioc (-daySeconds / 2) (daySeconds / 2) := by
  rw [show daySeconds / 2 = -daySeconds / 2 + daySeconds by linarith]
  exact toIocMod_mem_Ioc daySeconds_pos _ _

theorem circularDifference_abs_le (d : ℝ) : |circularDifference d| ≤ daySeconds / 2 := by
  obtain ⟨hl, hu⟩ := circularDifference_mem d
  exact abs_le.mpr ⟨by linarith, hu⟩

theorem circularDifference_add_turns (d : ℝ) (turns : ℤ) :
    circularDifference (d + (turns : ℝ) * daySeconds) = circularDifference d := by
  simpa only [circularDifference, zsmul_eq_mul] using
    toIocMod_add_zsmul daySeconds_pos (-daySeconds / 2) d turns

/-- A uniform component envelope gives a least upper bound no larger than that
    envelope. The bound holds over the explicitly supplied nonempty support. -/
theorem leastUpperBound_of_bound {ι : Type*} {support : Set ι} {difference : ι → ℝ} {bound : ℝ}
    (hn : support.Nonempty) (h : ∀ c ∈ support, |difference c| ≤ bound) :
    IsLUB (magnitudes support difference) (sSup (magnitudes support difference)) ∧
      sSup (magnitudes support difference) ≤ bound := by
  have lub := isLUB_csSup (hn.image (fun c => |difference c|)) (Proofs.Science.Astronomy.Noon.bddAbove_magnitudes h)
  exact ⟨lub, lub.2 (fun _ ⟨c, hc, hval⟩ => hval ▸ h c hc)⟩

theorem greatest_of_witness {ι : Type*} {support : Set ι} {difference : ι → ℝ} {bound : ℝ}
    (h : ∀ c ∈ support, |difference c| ≤ bound)
    (witness : ∃ c ∈ support, |difference c| = bound) :
    IsGreatest (magnitudes support difference) bound :=
  Proofs.Science.Astronomy.Noon.greatest_of_witness h witness

theorem greatest_of_finite {ι : Type*} {support : Set ι} {difference : ι → ℝ}
    (hn : support.Nonempty) (hf : support.Finite) :
    IsGreatest (magnitudes support difference) (sSup (magnitudes support difference)) :=
  Proofs.Science.Astronomy.Noon.greatest_of_finite hn hf

/-- A captured subset yields a lower bound on the worst-case supremum. -/
theorem captured_le_worst {ι : Type*} {captured support : Set ι} {difference : ι → ℝ}
    (hn : captured.Nonempty) (hsub : captured ⊆ support)
    (hb : BddAbove (magnitudes support difference)) :
    sSup (magnitudes captured difference) ≤ sSup (magnitudes support difference) :=
  csSup_le_csSup hb (hn.image _) (Set.image_mono hsub)

end Silmaril.Science.Astronomy.Noon
