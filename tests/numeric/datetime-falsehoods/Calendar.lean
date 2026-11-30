module

public import Silmaril.Numeric.DayIndex.ISOWeek.Thms
public import Silmaril.Numeric.Gregorian.Thms
public import Silmaril.Numeric.Gregorian.ISODate.Thms
public import Silmaril.Numeric.Gregorian.Month.Thms
public import Silmaril.Numeric.HistoricalLeapYear.Thms
public import Silmaril.Numeric.Julian.Thms
-- Match the historical-leap regressions' kernel reduction of Std's date fields.
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

/-! # Infinite Undo time falsehoods, batch C

Day indices advance by one per natural day. Civil labels, interval membership,
and seconds on a fixed-rate clock are separate observations. See Calendar.md
for the fixture sources and the inventory row mapping.
-/

@[expose] public section

namespace Silmaril.Numeric.DateTimeFalsehoods.Calendar

open Gregorian (CivilDate CivilMonth MonthInterval WeekDate)

-- F02, F04, M07 and M13

def MonthLengthIn (lengths : List Nat) (days : Nat) : Prop := days ∈ lengths

/-- A model with alternating short and long months, irrespective of year. -/
def alternatingMonthLength (month : Nat) : Nat := if month % 2 = 0 then 30 else 31

theorem alternating_month_lengths (month : Nat) :
    MonthLengthIn [30, 31] (alternatingMonthLength month) := by
  unfold MonthLengthIn alternatingMonthLength
  split <;> simp

/-- A Gregorian month interval realizes the count given by its year and month. -/
def MonthLengthMatchesGregorian (month : CivilMonth) (count : Int) : Prop :=
  count = Gregorian.daysInMonth month.year month.month

theorem gregorian_interval_month_length {month : CivilMonth} {bounds : MonthInterval}
    (encoded : month.interval? = some bounds) :
    MonthLengthMatchesGregorian month (bounds.stop - bounds.start) :=
  CivilMonth.interval_length encoded

theorem february2023_length :
    (⟨2023, 2⟩ : CivilMonth).interval? = some ⟨19389, 19417⟩ ∧
    Gregorian.daysInMonth 2023 2 = 28 ∧
    ¬ MonthLengthIn [30, 31] (Gregorian.daysInMonth 2023 2) := by
  unfold MonthLengthIn
  decide +kernel

theorem gregorian_month_lengths (month : CivilMonth) (valid : month.Valid) :
    MonthLengthIn [28, 29, 30, 31] (Gregorian.daysInMonth month.year month.month) := by
  unfold CivilMonth.Valid at valid
  rw [Gregorian.daysInMonth_eq, ite_eq_left valid]
  unfold MonthLengthIn
  split
  · split <;> simp
  · split <;> simp

theorem common_february_length (year : Int) (common : Gregorian.isLeapYear year = false) :
    MonthLengthIn [28] (Gregorian.daysInMonth year 2) := by
  simp [MonthLengthIn, Gregorian.daysInMonth_eq, common]

theorem february1900_and_2000 :
    ¬ (⟨1900, 2, 29⟩ : CivilDate).Valid ∧ (⟨2000, 2, 29⟩ : CivilDate).Valid ∧
    ¬ MonthLengthIn [28] (Gregorian.daysInMonth 2000 2) := by
  unfold MonthLengthIn
  decide +kernel

/-- ICU 76.1 CE calendar month starts in integer Julian day numbers.
    The index is zero-based, so index 12 is the thirteenth month. -/
def copticMonthStart (year : Int) (month : Fin 13) : Int :=
  1824665 + 365 * year + year / 4 + 30 * (month.val : Int)

/-- The last month's actual length comes from the following New Year. -/
def copticMonthLength (year : Int) (month : Fin 13) : Int :=
  (if h : month.val + 1 < 13 then copticMonthStart year ⟨month.val + 1, h⟩
   else copticMonthStart (year + 1) 0) - copticMonthStart year month

def copticDay? (year : Int) (month : Fin 13) (day : Nat) : Option Int :=
  if 1 ≤ day ∧ (day : Int) ≤ copticMonthLength year month then
    some (copticMonthStart year month + (day : Int) - 1)
  else none

theorem coptic_thirteenth_month_length (year : Int) :
    copticMonthLength year 12 = if year % 4 = 3 then 6 else 5 := by
  change 1824665 + 365 * (year + 1) + (year + 1) / 4 + 0 -
    (1824665 + 365 * year + year / 4 + 360) = _
  split <;> omega

theorem coptic_month_end :
    copticMonthLength 1738 12 = 5 ∧ copticMonthLength 1739 12 = 6 ∧
    ¬ MonthLengthIn [28, 29, 30, 31] (copticMonthLength 1738 12).toNat ∧
    ¬ MonthLengthIn [28, 29, 30, 31] (copticMonthLength 1739 12).toNat ∧
    copticDay? 1738 12 5 = some 2459833 ∧ copticDay? 1738 12 6 = none ∧
    copticDay? 1739 0 1 = some 2459834 ∧
    copticDay? 1739 12 6 = some 2460199 ∧ copticDay? 1739 12 7 = none ∧
    copticDay? 1740 0 1 = some 2460200 := by
  unfold MonthLengthIn
  decide +kernel

theorem julian_february1900_length :
    Julian.daysInMonth 1900 2 = 29 ∧
    ¬ MonthLengthMatchesGregorian ⟨1900, 2⟩ (Julian.daysInMonth 1900 2) := by
  unfold MonthLengthMatchesGregorian
  decide +kernel

-- F03 and M67

def YearLengthIn (lengths : List Int) (start stop : DayIndex) : Prop :=
  stop - start ∈ lengths

def fixedYearStart (year : Int) : DayIndex := 365 * year

theorem fixed_year_length (year : Int) :
    YearLengthIn [365] (fixedYearStart year) (fixedYearStart (year + 1)) := by
  unfold YearLengthIn fixedYearStart
  have width : 365 * (year + 1) - 365 * year = 365 := by omega
  simp [width]

theorem gregorian_year_lengths (year : Int) :
    YearLengthIn [365, 366] (Gregorian.yearStart year) (Gregorian.yearStart (year + 1)) := by
  rw [YearLengthIn, Gregorian.yearStart_succ]
  have width : Gregorian.yearStart year + (Gregorian.daysInYear year : Int) -
      Gregorian.yearStart year = Gregorian.daysInYear year := by omega
  rw [width]
  unfold Gregorian.daysInYear
  split <;> decide

theorem gregorian2024_length :
    (⟨2024, 1, 1⟩ : CivilDate).toEpochDay? = some 19723 ∧
    (⟨2025, 1, 1⟩ : CivilDate).toEpochDay? = some 20089 ∧
    Gregorian.yearStart 2025 - Gregorian.yearStart 2024 = 366 ∧
    ¬ YearLengthIn [365] (Gregorian.yearStart 2024) (Gregorian.yearStart 2025) := by
  unfold YearLengthIn
  decide +kernel

-- F05

def secondsPerDay : Int := 86400

def SameBucketAfter {α : Type} (bucket : Int → α) (step start : Int) : Prop :=
  bucket start = bucket (start + step)

/-- A fixed-width bucket with enough room contains both readings. Width, start
    and step are expressed in the same units. -/
theorem same_bucket_after_of_room {width start step : Int}
    (positive : 0 < width) (forward : 0 ≤ step) (room : start % width + step < width) :
    SameBucketAfter (fun t => t / width) step start := by
  change start / width = (start + step) / width
  symm
  apply (Int.ediv_eq_iff_of_pos positive).2
  have division := Int.ediv_mul_add_emod start width
  have remainder := Int.emod_nonneg start (Int.ne_of_gt positive)
  omega

def civilDateAt (second : Int) : CivilDate := CivilDate.ofEpochDay (second / secondsPerDay)

def civilMonthAt (second : Int) : CivilMonth := CivilMonth.ofEpochDay (second / secondsPerDay)

/-- Include the ISO week-year in the key, since week numbers repeat. -/
def isoWeek (day : DayIndex) : Int × Nat :=
  let date := WeekDate.ofEpochDay day
  (date.year, date.week)

def isoWeekAt (second : Int) : Int × Nat := isoWeek (second / secondsPerDay)

theorem fixed_clock_day_always_changes (second : Int) :
    ¬ SameBucketAfter civilDateAt secondsPerDay second := by
  intro equal
  have dayEqual := congrArg CivilDate.toEpochDay? equal
  simp only [civilDateAt, CivilDate.toEpochDay?_ofEpochDay, Option.some.injEq] at dayEqual
  unfold secondsPerDay at dayEqual
  omega

theorem new_year_noon_crosses_buckets :
    let noon : Int := 19722 * secondsPerDay + 43200
    civilDateAt noon = ⟨2023, 12, 31⟩ ∧ civilDateAt (noon + secondsPerDay) = ⟨2024, 1, 1⟩ ∧
    isoWeekAt noon = (2023, 52) ∧ isoWeekAt (noon + secondsPerDay) = (2024, 1) ∧
    ¬ SameBucketAfter civilDateAt secondsPerDay noon ∧
    ¬ SameBucketAfter isoWeekAt secondsPerDay noon ∧
    ¬ SameBucketAfter civilMonthAt secondsPerDay noon := by
  unfold SameBucketAfter
  decide +kernel

-- F06 and F07

def WeekContainedIn {α : Type} (bucket : DayIndex → α) (monday : DayIndex) : Prop :=
  ∀ offset : Fin 7, bucket (monday + (offset.val : Int)) = bucket monday

/-- Equal-length months or years of whole weeks, anchored to an epoch Monday. -/
def weekAlignedBucket (extraWeeks : Nat) (day : DayIndex) : Int := ((day + 3) / 7) / (extraWeeks + 1)

theorem week_aligned_bucket_contains_week {monday : DayIndex}
    (startsMonday : DayIndex.weekday monday = 1) (weeks : Nat) :
    WeekContainedIn (weekAlignedBucket weeks) monday := by
  intro offset
  unfold weekAlignedBucket
  unfold DayIndex.weekday at startsMonday
  unfold DayIndex at *
  have sameWeek : (monday + (offset.val : Int) + 3) / 7 = (monday + 3) / 7 := by
    have := offset.isLt
    omega
  rw [sameWeek]

theorem iso_week_crosses_month :
    CivilDate.ofEpochDay 20178 = ⟨2025, 3, 31⟩ ∧ CivilDate.ofEpochDay 20184 = ⟨2025, 4, 6⟩ ∧
    (WeekDate.ofEpochDay 20178).weekday = 1 ∧ (WeekDate.ofEpochDay 20184).weekday = 7 ∧
    WeekContainedIn isoWeek 20178 ∧ ¬ WeekContainedIn CivilMonth.ofEpochDay 20178 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · unfold WeekContainedIn
    decide +kernel
  · intro contained
    exact (by decide +kernel : CivilMonth.ofEpochDay 20184 ≠ CivilMonth.ofEpochDay 20178)
      (contained 6)

theorem iso_week_crosses_year :
    CivilDate.ofEpochDay 20087 = ⟨2024, 12, 30⟩ ∧ CivilDate.ofEpochDay 20093 = ⟨2025, 1, 5⟩ ∧
    (WeekDate.ofEpochDay 20087).weekday = 1 ∧ (WeekDate.ofEpochDay 20093).weekday = 7 ∧
    isoWeek 20087 = (2025, 1) ∧ WeekContainedIn isoWeek 20087 ∧
    ¬ WeekContainedIn (fun day => (CivilDate.ofEpochDay day).year) 20087 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, ?_⟩
  · unfold WeekContainedIn
    decide +kernel
  · intro contained
    exact (by decide +kernel :
      (CivilDate.ofEpochDay 20093).year ≠ (CivilDate.ofEpochDay 20087).year) (contained 6)

/-- Keep the day field when taking the successor month. Admission requires
    both endpoints to be valid, so a target with no such day is rejected. -/
def monthShift? (date : CivilDate) : Option CivilDate :=
  let next := (⟨date.year, date.month⟩ : CivilMonth).next
  let target : CivilDate := ⟨next.year, next.month, date.day⟩
  if date.Valid ∧ target.Valid then some target else none

def MonthShiftStaysInYear (date : CivilDate) : Prop :=
  ∀ last, monthShift? date = some last → last.year = date.year

theorem month_shift_stays_in_year_before_december {date : CivilDate}
    (beforeDecember : date.month < 12) : MonthShiftStaysInYear date := by
  intro last shifted
  simp only [monthShift?, CivilMonth.next, ite_eq_right (Nat.ne_of_lt beforeDecember)] at shifted
  split at shifted
  · cases shifted
    rfl
  · contradiction

theorem december_month_shift_crosses_year :
    monthShift? ⟨2024, 12, 15⟩ = some ⟨2025, 1, 15⟩ ∧
    (⟨2024, 12, 15⟩ : CivilDate).toEpochDay? = some 20072 ∧
    20072 < Gregorian.yearStart 2025 ∧ Gregorian.yearStart 2025 < 20103 ∧
    (⟨2025, 1, 15⟩ : CivilDate).toEpochDay? = some 20103 ∧
    ¬ MonthShiftStaysInYear ⟨2024, 12, 15⟩ := by
  have shift : monthShift? ⟨2024, 12, 15⟩ = some ⟨2025, 1, 15⟩ := by decide +kernel
  refine ⟨shift, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro stays
  exact (by decide : (2025 : Int) ≠ 2024) (stays _ shift)

theorem gregorian_named_month_year {month : CivilMonth} {bounds : MonthInterval}
    {day : DayIndex} (encoded : month.interval? = some bounds) (member : bounds.Contains day) :
    (CivilDate.ofEpochDay day).year = month.year :=
  congrArg CivilMonth.year ((CivilMonth.contains_iff encoded).mp member)

-- M08, M13, M67 and M68

/-- Julian labels and Gregorian labels share an epoch-day axis. A Gregorian
    CivilDate record can also carry the raw Julian fields before validation. -/
def julianFields (date : Julian.CivilDate) : CivilDate := ⟨date.year, date.month, date.day⟩

def british1752Cut : DayIndex := Gregorian.yearStart 1752 + 257

/-- The legal year 1752 with its two January endpoints. Dates before the jump
    use Julian fields, dates from the jump onward use Gregorian fields. -/
def british1752Label? (day : DayIndex) : Option CivilDate :=
  if Julian.yearStart 1752 ≤ day ∧ day ≤ Gregorian.yearStart 1753 then
    if day < british1752Cut then some (julianFields (Julian.CivilDate.ofEpochDay day))
    else some (CivilDate.ofEpochDay day)
  else none

def ContiguousDayOfMonth (label : DayIndex → Option CivilDate) : Prop :=
  ∀ day first next, label day = some first → label (day + 1) = some next →
    next.day = first.day + 1 ∨ next.day = 1

def uniformMonthLabel (day : DayIndex) : CivilDate := ⟨day / 360, (day / 30 % 12).toNat + 1,
  (day % 30).toNat + 1⟩

theorem uniform_month_day_contiguous : ContiguousDayOfMonth (some ∘ uniformMonthLabel) := by
  intro day first next before after
  change some (uniformMonthLabel day) = some first at before
  change some (uniformMonthLabel (day + 1)) = some next at after
  cases before
  cases after
  simp only [uniformMonthLabel]
  unfold DayIndex at *
  omega

theorem contiguous_day_index (day : DayIndex) : day + 1 - day = 1 := by unfold DayIndex at *; omega

theorem british1752_label_jump :
    british1752Label? (british1752Cut - 1) = some ⟨1752, 9, 2⟩ ∧
    british1752Label? british1752Cut = some ⟨1752, 9, 14⟩ ∧
    ¬ ContiguousDayOfMonth british1752Label? := by
  have first : british1752Label? (british1752Cut - 1) = some ⟨1752, 9, 2⟩ := by decide +kernel
  have next : british1752Label? british1752Cut = some ⟨1752, 9, 14⟩ := by decide +kernel
  refine ⟨first, next, ?_⟩
  intro contiguous
  have step : british1752Cut - 1 + 1 = british1752Cut := by unfold DayIndex at *; omega
  exact (by decide : ¬ ((14 : Nat) = 2 + 1 ∨ (14 : Nat) = 1))
    (contiguous _ _ _ first (step ▸ next))

/-- The September fixture enumerates the whole supported year to count actual
    occurrences of that month label. Each element is one day index. -/
def british1752SeptemberLabels : List Nat :=
  (List.range (Gregorian.yearStart 1753 - Julian.yearStart 1752).toNat).filterMap fun (offset : Nat) => do
    let date ← british1752Label? (Julian.yearStart 1752 + (offset : Int))
    if date.month = 9 then some date.day else none

theorem british1752_september_length :
    british1752SeptemberLabels = [1, 2] ++ (List.range 17).map (· + 14) ∧
    british1752SeptemberLabels.length = 19 ∧
    ¬ MonthLengthMatchesGregorian ⟨1752, 9⟩ british1752SeptemberLabels.length := by
  have labels : british1752SeptemberLabels = [1, 2] ++ (List.range 17).map (· + 14) := by
    decide +kernel
  refine ⟨labels, by rw [labels]; decide, ?_⟩
  rw [labels]
  unfold MonthLengthMatchesGregorian
  decide +kernel

theorem british1752_year_length :
    british1752Label? (Julian.yearStart 1752) = some ⟨1752, 1, 1⟩ ∧
    british1752Label? (Gregorian.yearStart 1753) = some ⟨1753, 1, 1⟩ ∧
    Gregorian.yearStart 1753 - Julian.yearStart 1752 = 355 ∧
    ¬ YearLengthIn [365, 366] (Julian.yearStart 1752) (Gregorian.yearStart 1753) := by
  unfold YearLengthIn
  decide +kernel

-- M09

def UniqueLabelAt (labels : CivilDate → DayIndex → Prop) (day : DayIndex) : Prop :=
  ∀ first second, labels first day → labels second day → first = second

def gregorianLabel (label : CivilDate) (day : DayIndex) : Prop := label.toEpochDay? = some day

theorem gregorian_unique_label (day : DayIndex) : UniqueLabelAt gregorianLabel day := by
  intro first second hFirst hSecond
  exact (CivilDate.ofEpochDay_toEpochDay? hFirst).symm.trans (CivilDate.ofEpochDay_toEpochDay? hSecond)

def gregorianOrJulianLabel (label : CivilDate) (day : DayIndex) : Prop :=
  gregorianLabel label day ∨
    (⟨label.year, label.month, label.day⟩ : Julian.CivilDate).toEpochDay? = some day

theorem gregorian_julian_same_day :
    CivilDate.ofEpochDay (-25496) = ⟨1900, 3, 13⟩ ∧
    Julian.CivilDate.ofEpochDay (-25496) = ⟨1900, 2, 29⟩ ∧
    ¬ UniqueLabelAt gregorianOrJulianLabel (-25496) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro unique
  exact (by decide : (⟨1900, 3, 13⟩ : CivilDate) ≠ ⟨1900, 2, 29⟩)
    (unique _ _ (.inl (by unfold gregorianLabel; decide +kernel)) (.inr (by decide +kernel)))

/-- The CLDR 46 calendar preference ordering for territory EG. -/
def egyptCalendarPreference : List String :=
  ["gregorian", "coptic", "islamic", "islamic-civil", "islamic-tbla"]

theorem egypt_calendar_choices :
    "gregorian" ∈ egyptCalendarPreference ∧ "coptic" ∈ egyptCalendarPreference := by decide

-- M10, M11, M66 and M70

def FourYearLeapRule (isLeap : Int → Bool) : Prop :=
  ∀ year, isLeap year = true ↔ (4 : Int) ∣ year

def FourYearPeriodic (isLeap : Int → Bool) : Prop :=
  ∀ year cycles, isLeap (year + 4 * cycles) = isLeap year

theorem julian_leap_rule : FourYearLeapRule Julian.isLeapYear := Julian.isLeapYear_iff

theorem julian_leap_periodic : FourYearPeriodic Julian.isLeapYear := by
  intro year cycles
  unfold Julian.isLeapYear
  have h : (year + 4 * cycles) % 4 = year % 4 := by omega
  rw [h]

theorem gregorian_leap_rule_exception :
    ¬ (⟨1900, 2, 29⟩ : CivilDate).Valid ∧ (⟨1900, 2, 29⟩ : Julian.CivilDate).Valid ∧
    ¬ FourYearLeapRule Gregorian.isLeapYear ∧ ¬ FourYearPeriodic Gregorian.isLeapYear := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro rule
    have leap := (rule 1900).2 ⟨475, rfl⟩
    exact (by decide +kernel : Gregorian.isLeapYear 1900 ≠ true) leap
  · intro periodic
    exact (by decide +kernel : Gregorian.isLeapYear 2000 ≠ Gregorian.isLeapYear 1900)
      (periodic 1900 25)

theorem gregorian_common_year_has_no_feb29 (year : Int)
    (common : Gregorian.isLeapYear year = false) :
    (⟨year, 2, 29⟩ : CivilDate).toEpochDay? = none := by
  rw [CivilDate.toEpochDay?_eq_none_iff]
  simp [CivilDate.Valid, Gregorian.daysInMonth_eq, common]

open HistoricalLeapYear

theorem excel_phantom_has_no_day :
    Excel.Date1900.toLabel? 60 = some .fictitiousLeapDay ∧
    Excel.Date1900.toEpochDay? 60 = none :=
  ⟨(Excel.Date1900.toLabel?_eq_fictitiousLeapDay_iff 60).2 rfl,
    (Excel.Date1900.toEpochDay?_eq_none_iff 60).2 (Or.inr (Or.inr rfl))⟩

def ExpiryWorksOn (dates : CivilDate → Prop) : Prop :=
  ∀ date, dates date → Azure2012.expiryEpochDay? date ≠ none

def azureSupported (date : CivilDate) : Prop := date.Valid ∧ 1 ≤ date.year ∧ date.year ≤ 9998

theorem azure_expiry_ordinary_dates :
    ExpiryWorksOn (fun date => azureSupported date ∧ (date.month ≠ 2 ∨ date.day ≠ 29)) := by
  intro date ⟨⟨valid, low, high⟩, ordinary⟩ unavailable
  rcases (Azure2012.expiryEpochDay?_eq_none_iff date).mp unavailable with invalid | leapDay
  · exact invalid ⟨low, high, valid⟩
  · rcases ordinary with month | day
    · exact month leapDay.1
    · exact day leapDay.2

theorem azure_expiry_not_total : ¬ ExpiryWorksOn azureSupported := by
  intro total
  exact total ⟨2012, 2, 29⟩ (by unfold azureSupported; decide +kernel) (by decide +kernel)

-- M24 and M27

/-- Weekdays are Monday = 1 through Sunday = 7, as in DayIndex. -/
def weekStart (first : Int) (day : DayIndex) : DayIndex :=
  day - (DayIndex.weekday day - first) % 7

def WeeksStartMonday (start : DayIndex → DayIndex) : Prop :=
  ∀ day, DayIndex.weekday (start day) = 1

theorem monday_week_start_is_iso (day : DayIndex) :
    weekStart 1 day = day - (WeekDate.ofEpochDay day).weekday + 1 := by
  rw [WeekDate.weekday_ofEpochDay]
  unfold weekStart DayIndex.weekday DayIndex at *
  omega

theorem monday_weeks_start_monday : WeeksStartMonday (weekStart 1) := by
  intro day
  unfold weekStart DayIndex.weekday DayIndex at *
  omega

theorem us_gb_week_starts :
    CivilDate.ofEpochDay 20180 = ⟨2025, 4, 2⟩ ∧ DayIndex.weekday 20180 = 3 ∧
    weekStart 1 20180 = 20178 ∧ weekStart 7 20180 = 20177 ∧
    ¬ WeeksStartMonday (weekStart 7) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro start
  exact (by decide +kernel : DayIndex.weekday (weekStart 7 20180) ≠ 1) (start 20180)

/-- The selected CLDR rows describe inclusive cyclic ranges of weekdays. -/
def weekend (first last weekday : Int) : Prop := (weekday - first) % 7 ≤ (last - first) % 7

instance (first last weekday : Int) : Decidable (weekend first last weekday) :=
  inferInstanceAs (Decidable ((weekday - first) % 7 ≤ (last - first) % 7))

def WeekendIsSaturdaySunday (isWeekend : Int → Prop) : Prop :=
  ∀ weekday, 1 ≤ weekday → weekday ≤ 7 → (isWeekend weekday ↔ weekday = 6 ∨ weekday = 7)

theorem default_weekend : WeekendIsSaturdaySunday (weekend 6 7) := by
  intro weekday lower upper
  unfold weekend
  omega

theorem egypt_weekend :
    weekend 5 6 5 ∧ weekend 5 6 6 ∧ ¬ weekend 5 6 7 ∧ ¬ weekend 6 7 5 ∧
    ¬ WeekendIsSaturdaySunday (weekend 5 6) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro assumes
  exact (by decide : ¬ ((5 : Int) = 6 ∨ (5 : Int) = 7))
    ((assumes 5 (by decide) (by decide)).mp (by decide +kernel))

-- M25

/-- Boundary measured in nominal seconds relative to the midnight bearing the
    same date label. A negative offset moves the start to the preceding evening. -/
def boundaryDateAt (boundary second : Int) : CivilDate :=
  civilDateAt (second - boundary)

def ChangesAtMidnight (label : Int → CivilDate) : Prop :=
  ∀ day : DayIndex, label (day * secondsPerDay - 1) ≠ label (day * secondsPerDay)

theorem midnight_boundary : ChangesAtMidnight (boundaryDateAt 0) := by
  intro day equal
  have dayEqual := congrArg CivilDate.toEpochDay? equal
  simp only [boundaryDateAt, civilDateAt, Int.sub_zero, CivilDate.toEpochDay?_ofEpochDay,
    Option.some.injEq, secondsPerDay] at dayEqual
  omega

theorem supplied_sunset_boundary :
    let boundary : Int := -(6 * 3600)
    boundaryDateAt boundary (18 * 3600 - 1) = ⟨1970, 1, 1⟩ ∧
    boundaryDateAt boundary (18 * 3600) = ⟨1970, 1, 2⟩ ∧
    boundaryDateAt boundary (20 * 3600) ≠ boundaryDateAt 0 (20 * 3600) ∧
    ¬ ChangesAtMidnight (boundaryDateAt boundary) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro changes
  exact changes 1 (by decide +kernel)

-- M40

def january1 (year : Int) : Option DayIndex := (⟨year, 1, 1⟩ : CivilDate).toEpochDay?

def AdmitsAllIntegerYears (encode : Int → Option DayIndex) : Prop := ∀ year, encode year ≠ none

theorem gregorian_admits_all_years : AdmitsAllIntegerYears january1 := by
  intro year unavailable
  have invalid := (CivilDate.toEpochDay?_eq_none_iff _).mp unavailable
  apply invalid
  simp [CivilDate.Valid, Gregorian.daysInMonth_eq]

inductive EraYear where
  | bce (number : Nat)
  | ce (number : Nat)
  deriving DecidableEq

def toEraYear (year : Int) : EraYear :=
  if year ≤ 0 then .bce (1 - year).toNat else .ce year.toNat

def EraYear.toAstronomical : EraYear → Int
  | .bce number => 1 - number
  | .ce number => number

def EraYear.Positive : EraYear → Prop
  | .bce number | .ce number => 0 < number

theorem era_year_positive_and_roundtrip (year : Int) :
    (toEraYear year).Positive ∧ (toEraYear year).toAstronomical = year := by
  unfold toEraYear
  split <;> simp only [EraYear.Positive, EraYear.toAstronomical] <;> omega

theorem era_year_zero : toEraYear 0 = .bce 1 := by decide

/-- CPython 3.13.0's date-constructor year bounds, specialized to January 1. -/
def pythonJanuary1 (year : Int) : Option DayIndex :=
  if 1 ≤ year ∧ year ≤ 9999 then january1 year else none

theorem python_year_range :
    january1 (-1) = some (-719893) ∧ january1 0 = some (-719528) ∧
    pythonJanuary1 (-1) = none ∧ pythonJanuary1 0 = none ∧
    pythonJanuary1 1 = some (-719162) ∧ pythonJanuary1 10000 = none ∧
    ¬ AdmitsAllIntegerYears pythonJanuary1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro allYears
  exact allYears 0 (by decide +kernel)

-- M45 and M46

def mergeMonth (source target : CivilDate) : CivilDate := { target with month := source.month }

def MergeKeepsValid (source target : CivilDate) : Prop :=
  source.Valid → target.Valid → (mergeMonth source target).Valid

theorem merge_month_within_28 (source target : CivilDate) (smallDay : target.day ≤ 28) :
    MergeKeepsValid source target := by
  intro sourceValid targetValid
  obtain ⟨low, high, _, _⟩ := sourceValid
  have lengths := gregorian_month_lengths ⟨target.year, source.month⟩ ⟨low, high⟩
  have enough : 28 ≤ Gregorian.daysInMonth target.year source.month := by
    simp [MonthLengthIn] at lengths
    omega
  exact ⟨low, high, targetValid.2.2.1, Nat.le_trans smallDay enough⟩

theorem april_merge_invalid :
    (⟨2024, 4, 30⟩ : CivilDate).Valid ∧ (⟨2023, 1, 31⟩ : CivilDate).Valid ∧
    mergeMonth ⟨2024, 4, 30⟩ ⟨2023, 1, 31⟩ = ⟨2023, 4, 31⟩ ∧
    ¬ MergeKeepsValid ⟨2024, 4, 30⟩ ⟨2023, 1, 31⟩ := by
  unfold MergeKeepsValid
  decide +kernel

theorem leap_year_merge_invalid :
    Gregorian.isLeapYear 2024 = true ∧ Gregorian.isLeapYear 2000 = true ∧
    (⟨2024, 2, 29⟩ : CivilDate).Valid ∧ (⟨2000, 1, 31⟩ : CivilDate).Valid ∧
    mergeMonth ⟨2024, 2, 29⟩ ⟨2000, 1, 31⟩ = ⟨2000, 2, 31⟩ ∧
    ¬ MergeKeepsValid ⟨2024, 2, 29⟩ ⟨2000, 1, 31⟩ := by
  unfold MergeKeepsValid
  decide +kernel

end Silmaril.Numeric.DateTimeFalsehoods.Calendar
