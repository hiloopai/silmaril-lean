module

import Silmaril.Science.Astronomy.Noon.Thms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Silmaril.Science.Astronomy.Noon.Tests

noncomputable section

private def first : CivilCandidate 43200 := ⟨39600, 3600, by norm_num⟩
private def second : CivilCandidate 43200 := ⟨43200, 0, by norm_num⟩

example : (⟨∅, True⟩ : CivilCandidates 43200).IsGap := ⟨trivial, rfl⟩
example : ¬(⟨∅, False⟩ : CivilCandidates 43200).IsGap := fun h => h.1
example : (⟨{first, second}, False⟩ : CivilCandidates 43200).IsFold := by
  exact ⟨first, by simp, second, by simp, by norm_num [first, second]⟩

private def dateline : DayAssociation := ⟨43200, 0, -171⟩
private def east14 : CivilCandidate dateline.civilTarget := ⟨-7200, 50400, by norm_num [dateline]⟩

-- Same numbered phase day with a west longitude lift gives a nearly full-day difference.
example : signedDifference east14 ((SolarModel.mean (fun _ => 0)).frozenNoon dateline 0) = -91440 := by
  norm_num [signedDifference, east14, SolarModel.frozenNoon, SolarModel.mean,
    DayAssociation.solarTarget, longitudeSeconds, daySeconds, dateline]

-- With an explicit previous solar phase day the difference is only 5,040 seconds.
private def previousDay : DayAssociation := { dateline with solarDayShift := -1 }

example : signedDifference east14 ((SolarModel.mean (fun _ => 0)).frozenNoon previousDay 0) = -5040 := by
  norm_num [signedDifference, east14, SolarModel.frozenNoon, SolarModel.mean, previousDay,
    DayAssociation.solarTarget, longitudeSeconds, daySeconds, dateline]

example : circularDifference (-91440) = circularDifference (-5040) := by
  convert circularDifference_add_turns (-5040) (-1) using 1; norm_num [daySeconds]

private def primeMeridian : DayAssociation := ⟨43200, 0, 0⟩
private def varying : SolarModel := ⟨fun _ => 0, fun t => (t - 43180) / 2 + 5⟩

example : varying.residual primeMeridian 43190 = 0 := by
  norm_num [varying, SolarModel.residual, SolarModel.phase, DayAssociation.solarTarget,
    longitudeSeconds, primeMeridian]

example : varying.frozenNoon primeMeridian 43180 = 43195 := by
  norm_num [varying, SolarModel.frozenNoon, DayAssociation.solarTarget, longitudeSeconds, primeMeridian]

example : varying.residual primeMeridian 43191 = 3 / 2 := by
  norm_num [varying, SolarModel.residual, SolarModel.phase, DayAssociation.solarTarget,
    longitudeSeconds, primeMeridian]

private inductive Season where
  | winter | summer

private inductive Zone where
  | fixed | seasonal

private inductive Solar where
  | mean | apparent

private def civilOffset : Zone → Season → ℝ
  | .seasonal, .summer => 3600
  | _, _ => 0

private def equationOfTime : Solar → Season → ℝ
  | .mean, _ => 0
  | .apparent, .winter => -300
  | .apparent, .summer => 300

private def comparison (season : Season) (zone : Zone) (solar : Solar) : Case Season Unit Zone Solar where
  date := season
  site := ()
  zone := zone
  model := solar
  day := ⟨43200, 0, 5⟩
  civil := ⟨43200 - civilOffset zone season, civilOffset zone season, sub_add_cancel _ _⟩
  solarInstant := (SolarModel.mk (fun _ => 0) (fun _ => equationOfTime solar season)).frozenNoon
    ⟨43200, 0, 5⟩ 0

private theorem comparison_zone (season : Season) (zone : Zone) (solar : Solar) :
    (comparison season zone solar).zone = zone := rfl

private theorem comparison_difference (season : Season) (zone : Zone) (solar : Solar) :
    (comparison season zone solar).signedDifference =
      1200 - civilOffset zone season + equationOfTime solar season := by
  unfold Case.signedDifference comparison signedDifference SolarModel.frozenNoon
    DayAssociation.solarTarget longitudeSeconds
  norm_num
  ring

private def support (solar : Solar) : Set (Case Season Unit Zone Solar) :=
  {comparison .winter .fixed solar, comparison .summer .fixed solar,
    comparison .winter .seasonal solar, comparison .summer .seasonal solar}

private def zonedMagnitudes (solar : Solar) (zones : Set Zone) : Set ℝ :=
  magnitudes (inZones (support solar) zones) Case.signedDifference

private theorem fixed_or_seasonal_greatest (solar : Solar) (zone : Zone) :
    IsGreatest (zonedMagnitudes solar {zone})
      (max |(comparison .winter zone solar).signedDifference|
           |(comparison .summer zone solar).signedDifference|) := by
  have cases_eq : inZones (support solar) {zone} =
      {comparison .winter zone solar, comparison .summer zone solar} := by
    ext c
    simp only [inZones, support, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, hz⟩
      rcases hc with rfl | rfl | rfl | rfl <;> cases zone <;> simp_all [comparison_zone]
    · rintro (rfl | rfl) <;> cases zone <;> simp [comparison_zone]
  rw [zonedMagnitudes, cases_eq]
  apply greatest_of_witness
  · intro c hc
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · rcases le_total |(comparison .winter zone solar).signedDifference|
        |(comparison .summer zone solar).signedDifference| with h | h
    · exact ⟨_, by simp, (max_eq_right h).symm⟩
    · exact ⟨_, by simp, (max_eq_left h).symm⟩

private theorem fixed_mean : IsGreatest (zonedMagnitudes .mean {Zone.fixed}) 1200 := by
  convert fixed_or_seasonal_greatest .mean .fixed using 1
  norm_num [comparison_difference, civilOffset, equationOfTime]

private theorem seasonal_mean : IsGreatest (zonedMagnitudes .mean {Zone.seasonal}) 2400 := by
  convert fixed_or_seasonal_greatest .mean .seasonal using 1
  norm_num [comparison_difference, civilOffset, equationOfTime, max_def]

private theorem fixed_apparent : IsGreatest (zonedMagnitudes .apparent {Zone.fixed}) 1500 := by
  convert fixed_or_seasonal_greatest .apparent .fixed using 1
  norm_num [comparison_difference, civilOffset, equationOfTime, max_def]

private theorem seasonal_apparent : IsGreatest (zonedMagnitudes .apparent {Zone.seasonal}) 2100 := by
  convert fixed_or_seasonal_greatest .apparent .seasonal using 1
  norm_num [comparison_difference, civilOffset, equationOfTime, max_def]

-- A captured winter observation misses the attained seasonal worst case.
example : IsGreatest (magnitudes {comparison .winter .seasonal .apparent} Case.signedDifference) 900 := by
  apply greatest_of_witness
  · intro c hc
    rw [Set.mem_singleton_iff] at hc
    subst c
    norm_num [comparison_difference, civilOffset, equationOfTime]
  · refine ⟨_, Set.mem_singleton _, ?_⟩
    norm_num [comparison_difference, civilOffset, equationOfTime]

end

end Silmaril.Science.Astronomy.Noon.Tests
