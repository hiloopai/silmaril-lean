module

import Silmaril.Numeric.LeapAdjustment.Thms
import Silmaril.Numeric.TimeScale.Thms
import Silmaril.Numeric.UnixClock.Thms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
-- Reduce the Gregorian conversion for the supplied dates in the kernel.
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

/-! # Infinite Undo batch S: time coordinates and physical scales

Source pins, model scope and baseline checks are in the adjacent `TimeScale.md`.
-/

namespace Silmaril.Numeric.DatetimeFalsehoods.TimeScale

open Gregorian (CivilDate)
open Silmaril.Numeric.TimeScale (EarthOrientation Sourced TAI)
open UnixClock LeapAdjustment

noncomputable section

/-! ## M15 and M74: nominal increments and elapsed SI seconds -/

/-- A difference of readings, when both endpoint labels are admitted. -/
def intervalSeconds (encode : CivilLabel → Option ℝ) (start stop : CivilLabel) : Option ℝ := do
  let a ← encode start
  let b ← encode stop
  return b - a

/-- Every admitted nominal increment for this pair is also its physical increment. -/
def PreservesNominalDuration (physical : CivilLabel → Option ℝ)
    (start stop : CivilLabel) : Prop :=
  ∀ seconds, intervalSeconds civilToUnix? start stop = some seconds →
    intervalSeconds physical start stop = some seconds

/-- The uniform model may use a different physical origin. Its constant baseline cancels. -/
theorem uniform_preservesNominalDuration (baseline : Int) (start stop : CivilLabel) :
    PreservesNominalDuration ({ nominalSchedule with baseline := baseline }.toTAI?) start stop := by
  have encode (label : CivilLabel) (seconds : ℝ)
      (h : civilToUnix? label = some seconds) :
      { nominalSchedule with baseline := baseline }.toTAI? label =
        some (seconds + baseline) := by
    obtain ⟨day, hday, hlo, hhi, rfl⟩ := civilToUnix_eq_some_iff.mp h
    apply (Schedule.toTAI_eq_some_iff _).mpr
    refine ⟨day, hday, ⟨hlo, ?_⟩, ?_⟩
    · simpa [nominalSchedule, Schedule.dayLength, Schedule.adjustment] using hhi
    · simp [nominalSchedule, Schedule.midnight, Schedule.offset]
      ring
  intro seconds h
  cases ha : civilToUnix? start with
  | none => simp [intervalSeconds, ha] at h
  | some a =>
    cases hb : civilToUnix? stop with
    | none => simp [intervalSeconds, ha, hb] at h
    | some b =>
      simpa [intervalSeconds, encode start a ha, encode stop b hb]
        using (show some (b - a) = some seconds by simpa [intervalSeconds, ha, hb] using h)

private def dec31 : CivilDate := ⟨2016, 12, 31⟩
private def jan01 : CivilDate := ⟨2017, 1, 1⟩

private theorem ordinaryIersReadings {date : CivilDate} {day : Int} {second : ℝ}
    (hdate : date.toEpochDay? = some day) (hday : iersC72.supportsDay day)
    (hlen : 86400 ≤ iersSchedule.dayLength day) (hs : 0 ≤ second) (hs' : second < 86400) :
    civilToUnix? ⟨date, second⟩ = some ((day : ℝ) * 86400 + second) ∧
      iersToTAI? ⟨date, second⟩ = some ((iersSchedule.midnight day : ℝ) + second) := by
  have valid : iersSchedule.validSecond day second :=
    ⟨hs, lt_of_lt_of_le hs' (by exact_mod_cast hlen)⟩
  have dayAt : iersSchedule.dayAt ((iersSchedule.midnight day : ℝ) + second) = day := by
    apply iersSchedule.dayAt_eq_iff.mpr
    refine ⟨by linarith, ?_⟩
    rw [iersSchedule.midnight_succ, Int.cast_add]
    linarith [valid.2]
  refine ⟨civilToUnix_eq_some_iff.mpr ⟨day, hdate, hs, hs', rfl⟩,
    iersToTAI_eq_some_iff.mpr ⟨?_, iersSchedule.toTAI_eq_some_iff.mpr ⟨day, hdate, valid, rfl⟩⟩⟩
  rw [← c72_domain, History.mem_domain_iff]
  change iersC72.supportsDay (iersSchedule.dayAt _)
  rwa [dayAt]

private theorem dec31Readings (second : ℝ) (h : 0 ≤ second) (h' : second < 86400) :
    civilToUnix? ⟨dec31, second⟩ = some (1483142400 + second) ∧
      iersToTAI? ⟨dec31, second⟩ = some (1483142436 + second) := by
  have date : dec31.toEpochDay? = some 17166 := by decide +kernel
  have midnight : iersSchedule.midnight 17166 = 1483142436 := by decide +kernel
  have readings := ordinaryIersReadings date (by decide +kernel) (by decide +kernel) h h'
  norm_num [midnight] at readings
  exact readings

private theorem jan01Readings (second : ℝ) (h : 0 ≤ second) (h' : second < 86400) :
    civilToUnix? ⟨jan01, second⟩ = some (1483228800 + second) ∧
      iersToTAI? ⟨jan01, second⟩ = some (1483228837 + second) := by
  have date : jan01.toEpochDay? = some 17167 := by decide +kernel
  have midnight : iersSchedule.midnight 17167 = 1483228837 := by decide +kernel
  have readings := ordinaryIersReadings date (by decide +kernel) (by decide +kernel) h h'
  norm_num [midnight] at readings
  exact readings

theorem leapSecondIntervals :
    intervalSeconds civilToUnix? ⟨dec31, 86399⟩ ⟨jan01, 0⟩ = some 1 ∧
      intervalSeconds iersToTAI? ⟨dec31, 86399⟩ ⟨jan01, 0⟩ = some 2 := by
  obtain ⟨n₀, t₀⟩ := dec31Readings 86399 (by norm_num) (by norm_num)
  obtain ⟨n₁, t₁⟩ := jan01Readings 0 (by norm_num) (by norm_num)
  norm_num [intervalSeconds, n₀, n₁, t₀, t₁]

theorem leapSecondBreaksNominalDuration :
    ¬ PreservesNominalDuration iersToTAI? ⟨dec31, 86399⟩ ⟨jan01, 0⟩ := by
  intro h
  have he := h 1 leapSecondIntervals.1
  rw [leapSecondIntervals.2] at he
  norm_num at he

/-- Express the fixed hour in SI seconds using 60 minutes of 60 SI seconds. -/
def siHourSeconds : ℝ := 60 * 60

theorem adjacentUTCivilHours :
    intervalSeconds civilToUnix? ⟨dec31, 82800⟩ ⟨jan01, 0⟩ = some siHourSeconds ∧
    intervalSeconds civilToUnix? ⟨jan01, 0⟩ ⟨jan01, 3600⟩ = some siHourSeconds ∧
    intervalSeconds iersToTAI? ⟨dec31, 82800⟩ ⟨jan01, 0⟩ = some 3601 ∧
    intervalSeconds iersToTAI? ⟨jan01, 0⟩ ⟨jan01, 3600⟩ = some 3600 := by
  obtain ⟨n₀, t₀⟩ := dec31Readings 82800 (by norm_num) (by norm_num)
  obtain ⟨n₁, t₁⟩ := jan01Readings 0 (by norm_num) (by norm_num)
  obtain ⟨n₂, t₂⟩ := jan01Readings 3600 (by norm_num) (by norm_num)
  norm_num [intervalSeconds, siHourSeconds, n₀, n₁, n₂, t₀, t₁, t₂]

theorem leapHourBreaksNominalDuration :
    ¬ PreservesNominalDuration iersToTAI? ⟨dec31, 82800⟩ ⟨jan01, 0⟩ := by
  intro h
  have he := h siHourSeconds adjacentUTCivilHours.1
  rw [adjacentUTCivilHours.2.2.1] at he
  norm_num [siHourSeconds] at he

/-! ## M32: final UTC minute -/

/-- Elapsed SI seconds from 23:59:00 to the following midnight. -/
def finalMinuteSeconds (schedule : Schedule) (day : Int) : Int :=
  schedule.midnight (day + 1) - (schedule.midnight day + 86340)

theorem finalMinuteSeconds_eq (schedule : Schedule) (day : Int) :
    finalMinuteSeconds schedule day = 60 + schedule.adjustment (day + 1) := by
  rw [finalMinuteSeconds, schedule.midnight_succ, Schedule.dayLength]
  omega

theorem uniformFinalMinute (day : Int) : finalMinuteSeconds nominalSchedule day = 60 := by
  simp [finalMinuteSeconds_eq, nominalSchedule, Schedule.adjustment]

theorem insertionFinalMinute : finalMinuteSeconds iersSchedule 17166 = 61 := by
  rw [finalMinuteSeconds_eq]
  decide +kernel

theorem deletionFinalMinute :
    finalMinuteSeconds (⟨0, {1}, fun _ => .negative⟩ : Schedule) 0 = 59 := by
  rw [finalMinuteSeconds_eq]
  decide +kernel

/-! ## M34: ordinary civil labels and measured UT1 -/

theorem fixedGMTZeroCivil (t : TimeZone.UnixTime) :
    TimeZone.CivilReading.ofWall ((⟨0⟩ : TimeZone.Offset).toLocal t) =
      TimeZone.CivilReading.ofWall ⟨t.ticks⟩ := by
  simp [TimeZone.Offset.toLocal]

/-- Equality of scalar readings at one instant when both corrections are supplied. -/
def UT1AgreesWithUTC (t : TAI)
    (ut1MinusTAI taiMinusUTC : ℝ) : Prop :=
  t.seconds + ut1MinusTAI = t.seconds - taiMinusUTC

theorem ut1AgreesWithUTC_iff (t : TAI) (ut1MinusTAI taiMinusUTC : ℝ) :
    UT1AgreesWithUTC t ut1MinusTAI taiMinusUTC ↔ ut1MinusTAI + taiMinusUTC = 0 := by
  unfold UT1AgreesWithUTC
  constructor <;> intro h <;> linarith

theorem ut1AgreesWithUTC_iff_reading (data : EarthOrientation) (t : TAI)
    {sample : Sourced ℝ} (hsample : data.at? t = some sample) (taiMinusUTC : ℝ) :
    UT1AgreesWithUTC t sample.value taiMinusUTC ↔
      (data.ut1? t).map (fun reading => reading.value.seconds) = some (t.seconds - taiMinusUTC) := by
  simp [UT1AgreesWithUTC, EarthOrientation.ut1?, hsample, Sourced.map]

theorem zeroDUT1 (t : TAI) (taiMinusUTC : ℝ) :
    UT1AgreesWithUTC t (-taiMinusUTC) taiMinusUTC :=
  (ut1AgreesWithUTC_iff _ _ _).mpr (neg_add_cancel _)

/-- Bulletin B 450 §1, MJD 60829, with the same input as the landed TimeScale test. -/
theorem bulletinB450Disagrees :
    ¬ UT1AgreesWithUTC ⟨1748908837⟩ (289611 / 10000000 - 37) 37 := by
  rw [ut1AgreesWithUTC_iff]
  norm_num

/-! ## M65: clock readings across epochs -/

/-- Equality of recorded keys implies equality of the underlying reference instants. -/
def IdentifiesReference {Sample Key : Type} (key : Sample → Key)
    (reference : Sample → ℚ) : Prop :=
  ∀ a b, key a = key b → reference a = reference b

theorem fixedOffsetIdentifiesReference (offset : ℚ) :
    IdentifiesReference (fun t : ℚ => t + offset) id := by
  intro a b h
  exact add_right_cancel h

/-- A tagged sample carries its clock epoch and the reference instant in seconds. -/
def epochReading {Epoch : Type} (offset : Epoch → ℚ) (sample : Epoch × ℚ) : ℚ :=
  sample.2 + offset sample.1

theorem taggedReadingIdentifiesReference {Epoch : Type} (offset : Epoch → ℚ) :
    IdentifiesReference (fun sample => (sample.1, epochReading offset sample)) Prod.snd := by
  rintro ⟨tagA, a⟩ ⟨tagB, b⟩ h
  have htag : tagA = tagB := congrArg Prod.fst h
  subst tagB
  exact add_right_cancel (congrArg Prod.snd h)

inductive ClockEpoch where
  | capture
  | restore

/-- Invented namespace offsets in seconds for two epochs of one logical clock. -/
def traceOffset : ClockEpoch → ℚ
  | .capture => 0
  | .restore => -5

theorem restoredReadingAliases :
    epochReading traceOffset (.capture, 10) = 10 ∧
    epochReading traceOffset (.restore, 15) = 10 ∧
    ¬ IdentifiesReference (epochReading traceOffset) Prod.snd := by
  have a : epochReading traceOffset (.capture, 10) = 10 := by norm_num [epochReading, traceOffset]
  have b : epochReading traceOffset (.restore, 15) = 10 := by norm_num [epochReading, traceOffset]
  refine ⟨a, b, fun h => ?_⟩
  have he := h (.capture, 10) (.restore, 15) (a.trans b.symm)
  norm_num at he

/-! ## M65 and M73: constant proper-time rates -/

/-- An ideal clock on one worldline. Rate is proper seconds per coordinate second. -/
structure ProperClock where
  readingAtZero : ℚ
  rate : ℚ
  positive : 0 < rate

def ProperClock.read (clock : ProperClock) (t : ℚ) : ℚ :=
  clock.readingAtZero + clock.rate * t

def ProperClock.elapsed (clock : ProperClock) (start stop : ℚ) : ℚ :=
  clock.read stop - clock.read start

theorem ProperClock.elapsed_eq (clock : ProperClock) (start stop : ℚ) :
    clock.elapsed start stop = clock.rate * (stop - start) := by
  unfold ProperClock.elapsed ProperClock.read
  ring

theorem ProperClock.strictMono_read (clock : ProperClock) : StrictMono clock.read := by
  intro start stop h
  unfold ProperClock.read
  exact add_lt_add_right (mul_lt_mul_of_pos_left h clock.positive) _

def ProperDurationsAgree (a b : ProperClock) : Prop :=
  ∀ start stop : ℚ, start < stop → a.elapsed start stop = b.elapsed start stop

theorem equalRates_agree (a b : ProperClock) (h : a.rate = b.rate) :
    ProperDurationsAgree a b := by
  intro start stop _
  rw [a.elapsed_eq, b.elapsed_eq, h]

theorem elapsed_lt_of_rate_lt (a b : ProperClock) (rates : a.rate < b.rate)
    {start stop : ℚ} (ht : start < stop) : a.elapsed start stop < b.elapsed start stop := by
  rw [a.elapsed_eq, b.elapsed_eq]
  exact mul_lt_mul_of_pos_right rates (sub_pos.mpr ht)

def unitRateClock (readingAtZero : ℚ) : ProperClock := ⟨readingAtZero, 1, by norm_num⟩

def increasedRateClock (readingAtZero ε : ℚ) (hε : 0 < ε) : ProperClock :=
  ⟨readingAtZero, 1 + ε, by linarith⟩

theorem unitRates_agree (aOrigin bOrigin : ℚ) :
    ProperDurationsAgree (unitRateClock aOrigin) (unitRateClock bOrigin) :=
  equalRates_agree _ _ rfl

theorem positiveRateShift (aOrigin bOrigin ε : ℚ) (hε : 0 < ε) {start stop : ℚ}
    (ht : start < stop) :
    (unitRateClock aOrigin).elapsed start stop <
      (increasedRateClock bOrigin ε hε).elapsed start stop := by
  apply elapsed_lt_of_rate_lt _ _ _ ht
  change (1 : ℚ) < 1 + ε
  linarith

/-- Chou et al. (2010), Fig. 3B central fractional shift, in seconds per second. -/
def chouFractionalShift : ℚ := 41 / 10^18

theorem chouFractionalShift_pos : 0 < chouFractionalShift := by norm_num [chouFractionalShift]

/-- Conditional on assigning the observed central shift to fixed model rates. -/
theorem chouRateModelDisagrees :
    ¬ ProperDurationsAgree (unitRateClock 0)
      (increasedRateClock 0 chouFractionalShift chouFractionalShift_pos) := by
  intro h
  have ht : (0 : ℚ) < 1 := by norm_num
  exact (ne_of_lt (positiveRateShift 0 0 _ chouFractionalShift_pos ht)) (h 0 1 ht)

/-! ## M75: published decisions and future extensions -/

/-- Candidate schedules preserving the published prefix agree on the queried midnight. -/
def HistoryDeterminesAdjustment (history : History) (day : Int) : Prop :=
  ∀ a b : Schedule, AgreesThrough a history.schedule (history.endDay - 1) →
    AgreesThrough b history.schedule (history.endDay - 1) →
    a.adjustment day = b.adjustment day

theorem coveredAdjustment (history : History) (candidate : Schedule) {day : Int}
    (hday : history.supportsDay day)
    (hprefix : AgreesThrough candidate history.schedule (history.endDay - 1)) :
    history.adjustment? day = some (candidate.adjustment day) := by
  have hlast := hday.2
  rw [History.adjustment?, ite_eq_left hday, hprefix.2 day (by omega)]

theorem historyDeterminesCoveredAdjustment (history : History) {day : Int}
    (hday : history.supportsDay day) : HistoryDeterminesAdjustment history day := by
  intro a b ha hb
  exact Option.some.inj ((coveredAdjustment history a hday ha).symm.trans
    (coveredAdjustment history b hday hb))

/-- First June/December boundary after the C 72 table's expiry. -/
def futureCut : Int := 21000

theorem futureCutDate : (⟨2027, 7, 1⟩ : CivilDate).toEpochDay? = some futureCut := by decide +kernel

private def withFutureInsertion : Schedule :=
  { iersC72.schedule with
    transitions := insert futureCut iersC72.schedule.transitions
    leap := fun d => if d = futureCut then .positive else iersC72.schedule.leap d }

private theorem futureInsertionAgreesAway {day : Int} (h : day ≠ futureCut) :
    withFutureInsertion.adjustment day = iersC72.schedule.adjustment day := by
  simp [withFutureInsertion, Schedule.adjustment, h]

theorem futureCandidatesNextInsertion :
    NoAdjustmentsFrom iersC72.schedule iersC72.endDay ∧
      withFutureInsertion.adjustment futureCut = 1 ∧
      ∀ day ≥ iersC72.endDay, day < futureCut → withFutureInsertion.adjustment day = 0 := by
  have same : SameAdjustments iersC72.schedule iersC71.schedule := ⟨rfl, fun _ => rfl⟩
  have hflat := ((sameAdjustments_c71_iff _).mp same).2
  have cutoff : c71LastInsertionDay + 1 ≤ iersC72.endDay := by decide +kernel
  have flat : NoAdjustmentsFrom iersC72.schedule iersC72.endDay :=
    fun day hd => hflat day (cutoff.trans hd)
  refine ⟨flat, by decide +kernel, fun day hd hcut => ?_⟩
  rw [futureInsertionAgreesAway hcut.ne, flat day hd]

theorem publishedHistoryDoesNotDetermineFutureCut :
    iersC72.adjustment? futureCut = none ∧ ¬ HistoryDeterminesAdjustment iersC72 futureCut := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have hcut : iersC72.endDay ≤ futureCut := by decide +kernel
  have hPrefix : AgreesThrough withFutureInsertion iersC72.schedule (iersC72.endDay - 1) := by
    exact ⟨rfl, fun d hd => futureInsertionAgreesAway (by omega)⟩
  obtain ⟨flat, added, _⟩ := futureCandidatesNextInsertion
  have he := h withFutureInsertion iersC72.schedule hPrefix ⟨rfl, fun _ _ => rfl⟩
  rw [added, flat futureCut hcut] at he
  omega

end
end Silmaril.Numeric.DatetimeFalsehoods.TimeScale
