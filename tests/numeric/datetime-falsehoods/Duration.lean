module

import Silmaril.Numeric.Gregorian.Month.Thms
import Silmaril.Numeric.TimeZone.Thms
import Silmaril.Numeric.UnixClock.Thms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
-- Expose Std's Gregorian arithmetic for kernel reduction of the finite fixtures.
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

/-! # Infinite Undo duration checks (batch E)

The source pins, coordinate domains and fixture calculations are in [Duration.md](Duration.md).
-/

namespace Silmaril.Tests.DatetimeFalsehoods.Duration

set_option autoImplicit false

open Silmaril.Numeric
open Gregorian (CivilDate CivilMonth daysInMonth)
open TimeZone (CivilReading Offset Rules UnixTime nanosecondsPerDay)

-- M12 and M37

/-- The local calendar shift preserves the wall time of day on the uniform Gregorian
wall coordinate. Resolve its target only if exactly one supported instant matches. -/
def shiftCivilDays? (rules : Rules) (days : Int) (start : UnixTime) : Option UnixTime := do
  let wall ← rules.toLocal? start
  rules.resolve? ⟨wall.ticks + days * nanosecondsPerDay⟩ .unique

/-- Translation in nominal nanoseconds. A physical interpretation needs a clock law. -/
def shiftNominalDays (days : Int) (start : UnixTime) : UnixTime :=
  ⟨start.ticks + days * nanosecondsPerDay⟩

def CivilDaysMatchFixed (rules : Rules) (days : Int) (start : UnixTime) : Prop :=
  shiftCivilDays? rules days start = some (shiftNominalDays days start)

theorem civilDaysMatchFixed_fixedOffset (offset : Offset) (days : Int) (start : UnixTime) :
    CivilDaysMatchFixed (.fixed offset) days start := by
  cases start
  simp [CivilDaysMatchFixed, shiftCivilDays?, shiftNominalDays, Rules.toLocal?,
    Rules.offsetAt?, Rules.resolve?, Rules.candidates, Offset.toLocal, Offset.fromLocal]
  omega

theorem fixedDays_nominalDifference (days : Int) (start : UnixTime) :
    (shiftNominalDays days start).ticks - start.ticks = days * nanosecondsPerDay := by
  change start.ticks + days * nanosecondsPerDay - start.ticks = days * nanosecondsPerDay
  omega

def unix (seconds : Int) : UnixTime :=
  (⟨seconds⟩ : Timestamp.Ticks .utcInstant .second).denote

def local2025 (month day : Nat) (secondsOfDay : Int) : CivilReading :=
  ⟨⟨2025, month, day⟩, secondsOfDay * Timestamp.TickUnit.second.nanosecondsPerTick⟩

def newYork : Rules :=
  .scheduled ⟨unix 1735689600, unix 1767225600, Offset.ofSeconds (-18000),
    [⟨unix 1741503600, Offset.ofSeconds (-14400)⟩, ⟨unix 1762063200, Offset.ofSeconds (-18000)⟩],
    by decide +kernel⟩

theorem springDay_targets :
    newYork.toCivil? (unix 1741453200) = some (local2025 3 8 (12 * 3600)) ∧
    shiftCivilDays? newYork 1 (unix 1741453200) = some (unix 1741536000) ∧
    newYork.toCivil? (unix 1741536000) = some (local2025 3 9 (12 * 3600)) ∧
    shiftNominalDays 1 (unix 1741453200) = unix 1741539600 ∧
    newYork.toCivil? (unix 1741539600) = some (local2025 3 9 (13 * 3600)) := by
  decide +kernel

theorem springDay_refutesCivilDaysMatchFixed :
    ¬ CivilDaysMatchFixed newYork 1 (unix 1741453200) := by
  unfold CivilDaysMatchFixed
  decide +kernel

theorem springGap_hasNoCivilTarget :
    newYork.toCivil? (unix 1741419000) = some (local2025 3 8 (2 * 3600 + 30 * 60)) ∧
    newYork.civilCandidates? (local2025 3 9 (2 * 3600 + 30 * 60)) = some [] ∧
    shiftCivilDays? newYork 1 (unix 1741419000) = none := by
  decide +kernel

theorem springGap_refutesCivilDaysMatchFixed :
    ¬ CivilDaysMatchFixed newYork 1 (unix 1741419000) := by
  unfold CivilDaysMatchFixed
  rw [springGap_hasNoCivilTarget.2.2]
  decide

theorem springWeek_targets :
    newYork.toCivil? (unix 1741453200) = some (local2025 3 8 (12 * 3600)) ∧
    shiftCivilDays? newYork 7 (unix 1741453200) = some (unix 1742054400) ∧
    newYork.toCivil? (unix 1742054400) = some (local2025 3 15 (12 * 3600)) ∧
    shiftNominalDays 7 (unix 1741453200) = unix 1742058000 ∧
    (unix 1742054400).ticks - (unix 1741453200).ticks =
      167 * 3600 * Timestamp.TickUnit.second.nanosecondsPerTick := by
  decide +kernel

theorem fallWeek_targets :
    newYork.toCivil? (unix 1762012800) = some (local2025 11 1 (12 * 3600)) ∧
    shiftCivilDays? newYork 7 (unix 1762012800) = some (unix 1762621200) ∧
    newYork.toCivil? (unix 1762621200) = some (local2025 11 8 (12 * 3600)) ∧
    shiftNominalDays 7 (unix 1762012800) = unix 1762617600 ∧
    (unix 1762621200).ticks - (unix 1762012800).ticks =
      169 * 3600 * Timestamp.TickUnit.second.nanosecondsPerTick := by
  decide +kernel

theorem newYorkWeeks_refuteCivilDaysMatchFixed :
    ¬ CivilDaysMatchFixed newYork 7 (unix 1741453200) ∧
    ¬ CivilDaysMatchFixed newYork 7 (unix 1762012800) := by
  unfold CivilDaysMatchFixed
  decide +kernel

-- M38 and the nominal/elapsed handoff for M12 and M37

open UnixClock
open Set (Ico)

noncomputable section

/-- Both coordinates give endpoint values in seconds. A partial clock uses a subtype
of supported physical instants as the common event type. -/
def MeasuresElapsed {α : Type} (physical reading : α → ℝ) (start stop : α) : Prop :=
  reading stop - reading start = physical stop - physical start

theorem readingDifference_error {α : Type} (physical reading : α → ℝ) (start stop : α) :
    (reading stop - reading start) - (physical stop - physical start) =
      (reading stop - physical stop) - (reading start - physical start) := by
  linarith

theorem measuresElapsed_iff_equalError {α : Type} (physical reading : α → ℝ) (start stop : α) :
    MeasuresElapsed physical reading start stop ↔
      reading stop - physical stop = reading start - physical start := by
  unfold MeasuresElapsed
  constructor <;> intro h <;> linarith

theorem affine_measuresElapsed (origin start stop : ℝ) :
    MeasuresElapsed id (fun t => t + origin) start stop :=
  (measuresElapsed_iff_equalError ..).mpr (by simp)

/-- A synthetic unit-rate wall clock with one set operation at the cut. -/
def resetReading (cut change t : ℝ) : ℝ := t + if cut ≤ t then change else 0

theorem reset_readingDifference (cut change start stop : ℝ)
    (before : start < cut) (after : cut ≤ stop) :
    resetReading cut change stop - resetReading cut change start = stop - start + change := by
  simp [resetReading, not_le.mpr before, after]
  linarith

theorem reset_absoluteError (cut change start stop : ℝ) (before : start < cut) (after : cut ≤ stop) :
    |(resetReading cut change stop - resetReading cut change start) - (stop - start)| = |change| := by
  rw [reset_readingDifference cut change start stop before after, add_sub_cancel_left]

theorem reset_refutesMeasuresElapsed :
    ¬ MeasuresElapsed id (resetReading 60 (-30)) 0 120 := by
  unfold MeasuresElapsed
  rw [reset_readingDifference _ _ _ _ (by norm_num) (by norm_num)]
  norm_num

private theorem lastLeapMidnight : iersSchedule.midnight 17166 = 1483142436 := by
  decide +kernel

private theorem afterLastLeap : iersSchedule.midnight 17167 = 1483228837 := by
  decide +kernel

private theorem firstMidnight : iersSchedule.midnight iersFirstDay = 63072010 := by
  decide +kernel

private theorem endMidnight : iersSchedule.midnight iersEndDay = 1814140837 := by
  decide +kernel

private theorem iersSharp_afterLastLeap (t : ℝ) (ht : 1483228837 ≤ t) :
    iersSchedule.sharp t = t - 37 := by
  have hd : 17167 ≤ iersSchedule.dayAt t := by
    by_contra! h
    have hm := iersSchedule.midnight_strictMono.monotone
      (show iersSchedule.dayAt t + 1 ≤ 17167 by omega)
    have hu := (iersSchedule.dayAt_spec t).2
    rw [afterLastLeap] at hm
    exact (not_lt_of_ge (le_trans (by exact_mod_cast hm) ht)) hu
  have hf : iersSchedule.transitions.filter (· ≤ (17167 : Int)) = iersSchedule.transitions := by
    decide +kernel
  have ho : iersSchedule.offset (iersSchedule.dayAt t) = iersSchedule.offset 17167 := by
    unfold Schedule.offset
    rw [hf]
    congr 1
    apply Finset.filter_eq_self.mpr
    intro d hm
    have hmem : d ∈ iersSchedule.transitions.filter (· ≤ (17167 : Int)) := hf.symm ▸ hm
    exact le_trans (Finset.mem_filter.mp hmem).2 hd
  have hb : iersSchedule.baseline + iersSchedule.offset 17167 = 37 := by decide +kernel
  have h := iersSchedule.tai_sub_sharp t
  rw [Schedule.taiMinusUTC, ho, hb] at h
  norm_num at h
  linarith

/-- For physical instants in the 2025 UTC window, the forward relation gives exactly
the nominal second obtained by subtracting 37. The reverse direction gives the unique
physical preimage in this window for nominal seconds in the translated window. -/
theorem newYork2025_fiber_iff {t y : ℝ}
    (ht : t ∈ Ico (1735689637 : ℝ) 1767225637) :
    t ∈ iersUnix.fiber y ↔ y = t - 37 := by
  have hs := iersSharp_afterLastLeap t (le_trans (by norm_num) ht.1)
  have hd : t ∈ iersDomain := by
    simp only [iersDomain, firstMidnight, endMidnight, Set.mem_Ico]
    exact ⟨le_trans (by norm_num) ht.1, lt_trans ht.2 (by norm_num)⟩
  constructor
  · rintro ⟨_, h⟩
    change iersSchedule.sharp t = y at h
    exact h.symm.trans hs
  · intro h
    exact ⟨hd, hs.trans h.symm⟩

/-- For both endpoints in the nominal 2025 UTC support, lift by 37 seconds into the
physical window. The physical difference and nominal difference determine each other
with the same value in seconds. -/
theorem newYork2025_elapsed_eq_iff {first last elapsed : ℝ}
    (hfirst : first ∈ Ico (1735689600 : ℝ) 1767225600)
    (hlast : last ∈ Ico (1735689600 : ℝ) 1767225600) :
    first + 37 ∈ iersUnix.fiber first ∧ last + 37 ∈ iersUnix.fiber last ∧
      ((last + 37) - (first + 37) = elapsed ↔ last - first = elapsed) := by
  have lift (y : ℝ) (hy : y ∈ Ico (1735689600 : ℝ) 1767225600) :
      y + 37 ∈ iersUnix.fiber y := by
    obtain ⟨lo, hi⟩ := hy
    apply (newYork2025_fiber_iff ⟨?_, ?_⟩).mpr
    · linarith
    · linarith
    · linarith
  exact ⟨lift first hfirst, lift last hlast, by constructor <;> intro h <;> linarith⟩

theorem unix_seconds (seconds : Int) : unixSeconds (unix seconds) = seconds := by
  apply (unixSeconds_nanoseconds_eq_iff _ _).mpr
  norm_num [unix, Timestamp.Ticks.denote, Timestamp.TickUnit.nanosecondsPerTick]

theorem newYork2025_elapsedExamples :
    (1741536000 + 37 : ℝ) - (1741453200 + 37) = 23 * 3600 ∧
    (1741539600 + 37 : ℝ) - (1741453200 + 37) = 24 * 3600 ∧
    (1742054400 + 37 : ℝ) - (1741453200 + 37) = 167 * 3600 ∧
    (1762621200 + 37 : ℝ) - (1762012800 + 37) = 169 * 3600 ∧
    (1742058000 + 37 : ℝ) - (1741453200 + 37) = 604800 ∧
    (1762617600 + 37 : ℝ) - (1762012800 + 37) = 604800 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply (newYork2025_elapsed_eq_iff (by norm_num [Set.mem_Ico]) (by norm_num [Set.mem_Ico])).2.2.mpr <;>
    norm_num

def before2017 (secondOfDay : ℝ) : CivilLabel := ⟨⟨2016, 12, 31⟩, secondOfDay⟩
def start2017 : CivilLabel := ⟨⟨2017, 1, 1⟩, 0⟩

private theorem before2017_coordinates {secondOfDay : ℝ} (h₀ : 0 ≤ secondOfDay)
    (h₁ : secondOfDay < 86400) :
    civilToUnix? (before2017 secondOfDay) = some (1483142400 + secondOfDay) ∧
    iersToTAI? (before2017 secondOfDay) = some (1483142436 + secondOfDay) := by
  have hd : (⟨2016, 12, 31⟩ : CivilDate).toEpochDay? = some 17166 := by decide +kernel
  have hlen : iersSchedule.dayLength 17166 = 86401 := by decide +kernel
  constructor
  · exact civilToUnix_eq_some_iff.mpr ⟨17166, hd, h₀, h₁, by norm_num [before2017]⟩
  · refine iersToTAI_eq_some_iff.mpr ⟨?_, iersSchedule.toTAI_eq_some_iff.mpr ?_⟩
    · simp only [iersDomain, firstMidnight, endMidnight, Set.mem_Ico]
      constructor <;> norm_num <;> linarith
    · refine ⟨17166, hd, ⟨h₀, ?_⟩, by norm_num [before2017, lastLeapMidnight]⟩
      change secondOfDay < (iersSchedule.dayLength 17166 : ℝ)
      rw [hlen]
      norm_num
      linarith

theorem start2017_coordinates :
    civilToUnix? start2017 = some 1483228800 ∧ iersToTAI? start2017 = some 1483228837 := by
  have hd : start2017.date.toEpochDay? = some 17167 := by decide +kernel
  have hlen : iersSchedule.dayLength 17167 = 86400 := by decide +kernel
  constructor
  · exact civilToUnix_eq_some_iff.mpr ⟨17167, hd, by norm_num [start2017],
      by norm_num [start2017], by norm_num [start2017]⟩
  · refine iersToTAI_eq_some_iff.mpr ⟨by norm_num [iersDomain, firstMidnight, endMidnight],
      iersSchedule.toTAI_eq_some_iff.mpr ⟨17167, hd, ?_, by norm_num [afterLastLeap, start2017]⟩⟩
    norm_num [Schedule.validSecond, hlen, start2017]

theorem lastSecond2016_coordinates :
    civilToUnix? (before2017 86399) = some 1483228799 ∧
    iersToTAI? (before2017 86399) = some 1483228835 := by
  have h := before2017_coordinates (secondOfDay := 86399) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem lastMinute2016_coordinates :
    civilToUnix? (before2017 86340) = some 1483228740 ∧
    iersToTAI? (before2017 86340) = some 1483228776 := by
  have h := before2017_coordinates (secondOfDay := 86340) (by norm_num) (by norm_num)
  norm_num at h
  exact h

private theorem iersForward_eq_of_coordinates {label : CivilLabel} {t y : ℝ} (ht : t ∈ iersDomain)
    (hn : civilToUnix? label = some y) (hp : iersToTAI? label = some t) :
    iersUnix.forward ⟨t, ht⟩ = y := by
  obtain ⟨d, hd, _, _, hy⟩ := civilToUnix_eq_some_iff.mp hn
  exact (iersSchedule.sharp_toTAI (iersToTAI_eq_some_iff.mp hp).2 hd).trans hy.symm

def lastSecond2016 : iersUnix.domain :=
  ⟨1483228835, (iersToTAI_eq_some_iff.mp lastSecond2016_coordinates.2).1⟩
def lastMinute2016 : iersUnix.domain :=
  ⟨1483228776, (iersToTAI_eq_some_iff.mp lastMinute2016_coordinates.2).1⟩
def firstSecond2017 : iersUnix.domain :=
  ⟨1483228837, (iersToTAI_eq_some_iff.mp start2017_coordinates.2).1⟩

private theorem firstSecond2017_reading : iersUnix.forward firstSecond2017 = 1483228800 :=
  iersForward_eq_of_coordinates _ start2017_coordinates.1 start2017_coordinates.2

theorem leapSecond_differences :
    iersUnix.forward firstSecond2017 - iersUnix.forward lastSecond2016 = 1 ∧
      firstSecond2017.val - lastSecond2016.val = 2 := by
  have h := iersForward_eq_of_coordinates lastSecond2016.property
    lastSecond2016_coordinates.1 lastSecond2016_coordinates.2
  rw [firstSecond2017_reading, h]
  norm_num [firstSecond2017, lastSecond2016]

theorem leapSecond_refutesMeasuresElapsed :
    ¬ MeasuresElapsed Subtype.val iersUnix.forward lastSecond2016 firstSecond2017 := by
  unfold MeasuresElapsed
  rw [leapSecond_differences.1, leapSecond_differences.2]
  norm_num

-- M47

/-- Require both orders of application to give a defined, equal result. -/
def DayMonthCommuteAt {α : Type} (day month : α → Option α) (start : α) : Prop :=
  ∃ result, (day start >>= month) = some result ∧ (month start >>= day) = some result

/-- A calendar with 30 days in every month is a pair of translations on signed epoch days. -/
theorem uniformMonth_commutes (start : Int) :
    DayMonthCommuteAt (fun d => some (d + 1)) (fun d => some (d + 30)) start := by
  refine ⟨start + 1 + 30, rfl, ?_⟩
  change some (start + 30 + 1) = some (start + 1 + 30)
  congr 1
  omega

def nextDay? (date : CivilDate) : Option CivilDate :=
  date.toEpochDay?.map fun day => CivilDate.ofEpochDay (day + 1)

/-- Appendix E.1 restricted to P1M and date-only inputs with valid Gregorian fields. -/
def nextMonthClipped? (date : CivilDate) : Option CivilDate := do
  let _ ← date.toEpochDay?
  let target := (⟨date.year, date.month⟩ : CivilMonth).next
  some ⟨target.year, target.month, min date.day (daysInMonth target.year target.month)⟩

theorem appendixE_orders :
    (nextDay? ⟨2000, 3, 30⟩ >>= nextMonthClipped?) = some ⟨2000, 4, 30⟩ ∧
    (nextMonthClipped? ⟨2000, 3, 30⟩ >>= nextDay?) = some ⟨2000, 5, 1⟩ := by
  decide +kernel

theorem appendixE_refutesDayMonthCommute :
    ¬ DayMonthCommuteAt nextDay? nextMonthClipped? ⟨2000, 3, 30⟩ := by
  rintro ⟨result, h₁, h₂⟩
  rw [appendixE_orders.1] at h₁
  rw [appendixE_orders.2, ← h₁] at h₂
  exact (by decide : (some ⟨2000, 5, 1⟩ : Option CivilDate) ≠ some ⟨2000, 4, 30⟩) h₂

/-- Appendix E.1 uses uniform 60-second minutes. At this UTC boundary the same
ordinary endpoints are 60 nominal seconds and 61 SI seconds apart. -/
theorem leapMinute_differences :
    iersUnix.forward firstSecond2017 - iersUnix.forward lastMinute2016 = 60 ∧
      firstSecond2017.val - lastMinute2016.val = 61 := by
  have h := iersForward_eq_of_coordinates lastMinute2016.property
    lastMinute2016_coordinates.1 lastMinute2016_coordinates.2
  rw [firstSecond2017_reading, h]
  norm_num [firstSecond2017, lastMinute2016]

theorem leapMinute_refutesMeasuresElapsed :
    ¬ MeasuresElapsed Subtype.val iersUnix.forward lastMinute2016 firstSecond2017 := by
  unfold MeasuresElapsed
  rw [leapMinute_differences.1, leapMinute_differences.2]
  norm_num

theorem appendixE_minute_rollover :
    (civilToUnix? (before2017 86340)).map (fun t => unixToCivil (t + 60)) = some start2017 := by
  rw [lastMinute2016_coordinates.1, Option.map_some]
  congr 1
  apply unixToCivil_civilToUnix
  norm_num [start2017_coordinates.1]

theorem fixedMinute_landsOnLeapSecond :
    iersOfTAI? (lastMinute2016.val + 60) = some (before2017 86400) := by
  apply iers_roundtrip.mp
  refine iersToTAI_eq_some_iff.mpr ⟨?_, iersSchedule.toTAI_eq_some_iff.mpr ?_⟩
  · norm_num [lastMinute2016, iersDomain, firstMidnight, endMidnight]
  · have hlen : iersSchedule.dayLength 17166 = 86401 := by decide +kernel
    refine ⟨17166, by decide +kernel, ?_, ?_⟩ <;>
      norm_num [before2017, Schedule.validSecond, hlen, lastLeapMidnight, lastMinute2016]

end
end Silmaril.Tests.DatetimeFalsehoods.Duration
