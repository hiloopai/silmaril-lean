module

public import Silmaril.Numeric.TimeZone.Thms
public import Silmaril.Numeric.TimeZone.Named.Iana2025b.Defs
public import Silmaril.Numeric.TimeZone.Policy.Thms
public import Silmaril.Numeric.UnixClock.Thms
-- Reduce the Std calendar arithmetic used by the finite fixtures.
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

/-! # Infinite Undo, batch Z

See Zone.md for support, source rows and reproduction. Zone conversion uses
nominal Unix nanoseconds. The separate F01a comparison uses elapsed SI seconds.
-/

set_option autoImplicit false

@[expose] public section

namespace Silmaril.Numeric.DateTimeFalsehoods.Zone

open TimeZone Timestamp

def nanos (seconds : Int) : Int := seconds * 1000000000

def unix (seconds : Int) : UnixTime := ⟨nanos seconds⟩

def wall (seconds : Int) : WallTime := ⟨nanos seconds⟩

def midnight (epochDay : Int) : WallTime := ⟨epochDay * nanosecondsPerDay⟩

def civil (year : Int) (month day : Nat) (secondsOfDay : Int) : CivilReading :=
  ⟨⟨year, month, day⟩, nanos secondsOfDay⟩

def fixed (seconds : Int) : Rules := .fixed (Offset.ofSeconds seconds)

/-- Build a schedule with second-valued bounds, steps and offsets. -/
def bounded (start stop initial : Int) (cuts : List (Int × Int))
    (ordered : Schedule.Ordered (unix start) (unix stop)
      (cuts.map fun (atSecond, offset) => ⟨unix atSecond, Offset.ofSeconds offset⟩)) : Rules :=
  .scheduled ⟨unix start, unix stop, Offset.ofSeconds initial,
    cuts.map (fun (atSecond, offset) => ⟨unix atSecond, Offset.ofSeconds offset⟩), ordered⟩

/-- The shared IANA 2025b New York rules for F01a and M69. -/
def newYork2025 : Rules := Iana2025b.newYork2025.rules

def london2025 : Rules :=
  bounded 1735689600 1767225600 0 [(1743296400, 3600), (1761440400, 0)]
    (by decide +kernel)

def lordHowePolicy2025 : PolicySchedule :=
  ⟨"Australia/Lord_Howe", ⟨1735689600⟩, ⟨1767225600⟩, ⟨37800, 1800⟩,
    [⟨⟨1743865200⟩, ⟨37800, 0⟩⟩, ⟨⟨1759591800⟩, ⟨37800, 1800⟩⟩], by decide +kernel⟩

def lordHowe2025 : Rules := lordHowePolicy2025.namedZone.rules

def kathmandu2025 : Rules :=
  bounded 1735689600 1767225600 20700 [] (by decide +kernel)

/-! ## F01a. Length of a local day between unique consecutive midnights -/

/-- The rule gives a fixed nominal day wherever both adjacent midnights have
    unique candidates in its support. The predicate is about nominal duration. -/
def FixedNominalDay (rules : Rules) : Prop :=
  ∀ (day : Int) (first next : UnixTime),
    rules.candidates (midnight day) = [first] →
    rules.candidates (midnight (day + 1)) = [next] →
    next.ticks - first.ticks = nanosecondsPerDay

theorem fixedNominalDay_fixed (offset : Offset) : FixedNominalDay (.fixed offset) := by
  intro day first next firstUnique nextUnique
  change [offset.fromLocal (midnight day)] = [first] at firstUnique
  change [offset.fromLocal (midnight (day + 1))] = [next] at nextUnique
  have h₁ := List.cons.inj firstUnique |>.1
  have h₂ := List.cons.inj nextUnique |>.1
  rw [← h₁, ← h₂]
  change (day + 1) * nanosecondsPerDay - offset.nanoseconds -
    (day * nanosecondsPerDay - offset.nanoseconds) = nanosecondsPerDay
  rw [Int.add_mul, Int.one_mul]
  omega

theorem newYork2025_23h_25h :
    newYork2025.candidates (midnight 20156) = [unix 1741496400] ∧
    newYork2025.candidates (midnight 20157) = [unix 1741579200] ∧
    (unix 1741579200).ticks - (unix 1741496400).ticks = nanos (23 * 3600) ∧
    newYork2025.candidates (midnight 20394) = [unix 1762056000] ∧
    newYork2025.candidates (midnight 20395) = [unix 1762146000] ∧
    (unix 1762146000).ticks - (unix 1762056000).ticks = nanos (25 * 3600) := by
  decide +kernel

theorem not_fixedNominalDay_newYork2025 : ¬ FixedNominalDay newYork2025 := by
  intro h
  have same := h 20156 _ _ newYork2025_23h_25h.1 newYork2025_23h_25h.2.1
  exact (by decide +kernel :
    (unix 1741579200).ticks - (unix 1741496400).ticks ≠ nanosecondsPerDay) same

/-- TAI seconds from the TAI epoch at an ordinary whole Unix second, using
    the beginning of its UTC day and its within-day second. Use this in the
    supplied UTC schedule's supported step era. -/
def ordinaryTAISecond (schedule : UnixClock.Schedule) (time : Ticks .utcInstant .second) : Int :=
  schedule.midnight (time.ticks / 86400) + time.ticks % 86400

/-- Equal cumulative UTC leap offsets at the two ordinary endpoints suffice
    for equality of the SI and nominal second counts. -/
theorem elapsedSI_eq_nominal_of_equal_utc_offsets (schedule : UnixClock.Schedule)
    (first next : Ticks .utcInstant .second)
    (h : schedule.offset (first.ticks / 86400) = schedule.offset (next.ticks / 86400)) :
    ordinaryTAISecond schedule next - ordinaryTAISecond schedule first =
      next.ticks - first.ticks := by
  simp [ordinaryTAISecond, UnixClock.Schedule.midnight, h]
  omega

theorem newYork2025_elapsedSI :
    ordinaryTAISecond UnixClock.iersSchedule ⟨1741579200⟩ -
      ordinaryTAISecond UnixClock.iersSchedule ⟨1741496400⟩ = 23 * 3600 ∧
    ordinaryTAISecond UnixClock.iersSchedule ⟨1762146000⟩ -
      ordinaryTAISecond UnixClock.iersSchedule ⟨1762056000⟩ = 25 * 3600 := by
  decide +kernel

theorem newYork2025_UTC_support :
    [1741496400, 1741579200, 1762056000, 1762146000].all
      (fun second => decide (UnixClock.iersFirstDay ≤ second / 86400 ∧
        second / 86400 < UnixClock.iersEndDay) &&
        UnixClock.iersSchedule.baseline + UnixClock.iersSchedule.offset (second / 86400) == 37) =
      true := by decide +kernel

/-! ## M01 and M35. Same-instant wall differences and seasonal UTC agreement -/

def wallDifference (left right : Rules) (time : UnixTime) : Option Int := do
  let l ← left.toLocal? time
  let r ← right.toLocal? time
  pure (l.ticks - r.ticks)

theorem wallDifference_eq_offsetDifference {left right : Rules} {time : UnixTime}
    {l r : Offset} (hl : left.offsetAt? time = some l) (hr : right.offsetAt? time = some r) :
    wallDifference left right time = some (l.nanoseconds - r.nanoseconds) := by
  have leftReading : left.toLocal? time = some (l.toLocal time) := by
    simp [Rules.toLocal?, hl]
  have rightReading : right.toLocal? time = some (r.toLocal time) := by
    simp [Rules.toLocal?, hr]
  simp [wallDifference, leftReading, rightReading,
    Rules.sameTime_discrepancy hl hr leftReading rightReading]

def ConstantWallDifference (left right : Rules) : Prop :=
  ∃ difference, ∀ time value, wallDifference left right time = some value → value = difference

theorem constantWallDifference_fixed (left right : Offset) :
    ConstantWallDifference (.fixed left) (.fixed right) := by
  refine ⟨left.nanoseconds - right.nanoseconds, fun _ _ h => ?_⟩
  rw [wallDifference_eq_offsetDifference (l := left) (r := right) rfl rfl] at h
  exact (Option.some.inj h).symm

theorem not_constantWallDifference_of_samples {left right : Rules} {first next : UnixTime}
    {a b : Int} (firstValue : wallDifference left right first = some a)
    (nextValue : wallDifference left right next = some b) (different : a ≠ b) :
    ¬ ConstantWallDifference left right := by
  rintro ⟨difference, h⟩
  exact different ((h _ _ firstValue).trans (h _ _ nextValue).symm)

theorem newYork_london_shift :
    wallDifference newYork2025 london2025 (unix 1741503599) = some (nanos (-18000)) ∧
    wallDifference newYork2025 london2025 (unix 1741503600) = some (nanos (-14400)) := by
  decide +kernel

theorem not_constantWallDifference_newYork_london :
    ¬ ConstantWallDifference newYork2025 london2025 :=
  not_constantWallDifference_of_samples newYork_london_shift.1 newYork_london_shift.2
    (by decide +kernel)

def AlwaysMatchesUTC (rules : Rules) : Prop :=
  ∀ time value, wallDifference rules (fixed 0) time = some value → value = 0

theorem alwaysMatchesUTC_fixedZero : AlwaysMatchesUTC (fixed 0) := by
  intro time value h
  have zero := wallDifference_eq_offsetDifference (time := time)
    (left := fixed 0) (right := fixed 0) rfl rfl
  exact Option.some.inj (h.symm.trans zero)

theorem london_winter_summer :
    wallDifference london2025 (fixed 0) (unix 1736899200) = some 0 ∧
    wallDifference london2025 (fixed 0) (unix 1752537600) = some (nanos 3600) := by
  decide +kernel

theorem not_alwaysMatchesUTC_london : ¬ AlwaysMatchesUTC london2025 :=
  fun h => (by decide +kernel : nanos 3600 ≠ 0) (h _ _ london_winter_summer.2)

/-! ## M04, M05, M06, M58. Seasonal cuts and their local labels -/

/-- UTC instant and scheduled wall boundary under the offset in force immediately
    before the cut. The boundary is the first skipped reading at a forward jump. -/
def cutBefore (rules : Rules) (instant : UnixTime) : Option CivilReading :=
  (rules.offsetAt? ⟨instant.ticks - 1⟩).map fun offset =>
    CivilReading.ofWall (offset.toLocal instant)

/-- Signed change in the effective offset in nanoseconds. -/
def offsetJump (rules : Rules) (instant : UnixTime) : Option Int := do
  let before ← rules.offsetAt? ⟨instant.ticks - 1⟩
  let after ← rules.offsetAt? instant
  pure (after.nanoseconds - before.nanoseconds)

def cuts (rules : Rules) : List UnixTime :=
  match rules with
  | .fixed _ => []
  | .scheduled schedule => schedule.transitions.map Transition.instant

/-- Select positive jumps for onset and negative jumps for ending. Use this
    classifier on windows whose nonzero changes are known seasonal changes. -/
def seasonalCuts (onset : Bool) (rules : Rules) : List (UnixTime × CivilReading) :=
  (cuts rules).filterMap fun instant => do
    let jump ← offsetJump rules instant
    if (if onset then 0 < jump else jump < 0) then
      (cutBefore rules instant).map (instant, ·)
    else none

def SameAnnualStart (left right : Rules) : Prop :=
  let fields := fun (cut : UnixTime × CivilReading) =>
    (cut.2.date.month, cut.2.date.day, cut.2.nanosecondsOfDay)
  (seasonalCuts true left).map fields = (seasonalCuts true right).map fields

def newYorkSpring2026 : Rules :=
  bounded 1767225600 1775001600 (-18000) [(1772953200, -14400)] (by decide +kernel)

/-- Invented policy with March 9 at 02:00 before the cut in both years. -/
def fixedMarchDate2026 : Rules :=
  bounded 1767225600 1775001600 (-18000) [(1773039600, -14400)] (by decide +kernel)

theorem sameAnnualStart_fixedMarchDate : SameAnnualStart newYork2025 fixedMarchDate2026 := by
  unfold SameAnnualStart
  decide +kernel

def weekdayIndex (day : Int) : Int := (day + 3) % 7

theorem newYork_recurring_march_start :
    seasonalCuts true newYork2025 = [(unix 1741503600, civil 2025 3 9 7200)] ∧
    seasonalCuts true newYorkSpring2026 = [(unix 1772953200, civil 2026 3 8 7200)] ∧
    (civil 2025 3 9 7200).date.toEpochDay? = some 20156 ∧
    (civil 2026 3 8 7200).date.toEpochDay? = some 20520 ∧
    weekdayIndex 20156 = 6 ∧ weekdayIndex 20520 = 6 := by decide +kernel

theorem not_sameAnnualStart_newYork : ¬ SameAnnualStart newYork2025 newYorkSpring2026 := by
  unfold SameAnnualStart
  decide +kernel

def SameCutInstants (onset : Bool) (left right : Rules) : Prop :=
  (seasonalCuts onset left).map Prod.fst = (seasonalCuts onset right).map Prod.fst

def SameCutDates (onset : Bool) (left right : Rules) : Prop :=
  (seasonalCuts onset left).map (·.2.date) = (seasonalCuts onset right).map (·.2.date)

def Participates (rules : Rules) : Prop := seasonalCuts true rules ≠ []

/-- Synthetic jurisdictions with different base offsets and synchronized cuts
    at 12:00 UTC on consecutive days. -/
def synchronized (base : Int) : Rules :=
  bounded 0 172800 base [(43200, base + 3600), (129600, base)] (by
    change 0 < 43200000000000 ∧ 43200000000000 < 129600000000000 ∧
      129600000000000 < (172800000000000 : Int)
    decide +kernel)

theorem synchronized_seasonal_cuts :
    SameCutInstants true (synchronized 0) (synchronized 3600) ∧
    SameCutInstants false (synchronized 0) (synchronized 3600) ∧
    SameCutDates true (synchronized 0) (synchronized 3600) ∧
    SameCutDates false (synchronized 0) (synchronized 3600) ∧
    Participates (synchronized 0) ∧ Participates (synchronized 3600) := by
  unfold SameCutInstants SameCutDates Participates
  decide +kernel

theorem newYork_london_cuts :
    seasonalCuts true newYork2025 = [(unix 1741503600, civil 2025 3 9 7200)] ∧
    seasonalCuts false newYork2025 = [(unix 1762063200, civil 2025 11 2 7200)] ∧
    seasonalCuts true london2025 = [(unix 1743296400, civil 2025 3 30 3600)] ∧
    seasonalCuts false london2025 = [(unix 1761440400, civil 2025 10 26 7200)] := by decide +kernel

theorem not_synchronized_newYork_london :
    ¬ SameCutInstants true newYork2025 london2025 ∧
    ¬ SameCutInstants false newYork2025 london2025 ∧
    ¬ SameCutDates true newYork2025 london2025 ∧
    ¬ SameCutDates false newYork2025 london2025 := by
  unfold SameCutInstants SameCutDates
  decide +kernel

theorem not_participates_kathmandu : ¬ Participates kathmandu2025 := by
  unfold Participates
  decide +kernel

def OneHourJumps (rules : Rules) : Prop :=
  ((cuts rules).filterMap (offsetJump rules)).all
    (fun delta => delta == 0 || delta.natAbs == (nanos 3600).natAbs) = true

theorem oneHourJumps_synchronized :
    OneHourJumps (synchronized 0) ∧
    (cuts (synchronized 0)).filterMap (offsetJump (synchronized 0)) =
      [nanos 3600, nanos (-3600)] := by
  unfold OneHourJumps
  decide +kernel

theorem lordHowe_halfHourJumps :
    (cuts lordHowe2025).filterMap (offsetJump lordHowe2025) =
      [nanos (-1800), nanos 1800] ∧ ¬ OneHourJumps lordHowe2025 := by
  unfold OneHourJumps
  decide +kernel

/-! ## M16. Consecutive weekday labels and consecutive realized dates -/

theorem friday_precedes_saturday (day : Int) (saturday : weekdayIndex day = 5) :
    weekdayIndex (day - 1) = 4 := by
  unfold weekdayIndex at *
  omega

def OnDay (day : Int) (reading : WallTime) : Prop :=
  (midnight day).ticks ≤ reading.ticks ∧ reading.ticks < (midnight (day + 1)).ticks

def DayRealized (rules : Rules) (day : Int) : Prop :=
  ∃ reading, OnDay day reading ∧ rules.candidates reading ≠ []

/-- Among realized dates two days apart, the intervening date is also realized.
    Realized endpoints exclude the edges of a bounded fixture as counterexamples. -/
def PreviousDayRealized (rules : Rules) : Prop :=
  ∀ day, DayRealized rules (day - 2) → DayRealized rules day → DayRealized rules (day - 1)

theorem dayRealized_fixed (offset : Offset) (day : Int) :
    DayRealized (.fixed offset) day := by
  refine ⟨midnight day, ⟨Int.le_refl _, ?_⟩, by simp [Rules.candidates]⟩
  change day * 86400000000000 < (day + 1) * 86400000000000
  omega

theorem previousDayRealized_fixed (offset : Offset) : PreviousDayRealized (.fixed offset) :=
  fun day _ _ => dayRealized_fixed offset (day - 1)

def apiaDateLine : Rules :=
  bounded 1325116800 1325462400 (-36000) [(1325239200, 50400)] (by decide +kernel)

theorem apia_thursday_to_saturday :
    apiaDateLine.toCivil? ⟨(unix 1325239200).ticks - 1⟩ =
      some ⟨⟨2011, 12, 29⟩, nanosecondsPerDay - 1⟩ ∧
    apiaDateLine.toCivil? (unix 1325239200) = some (civil 2011 12 31 0) ∧
    weekdayIndex 15337 = 3 ∧ weekdayIndex 15339 = 5 := by decide +kernel

theorem apia_skipped_friday (reading : WallTime) (h : OnDay 15338 reading) :
    apiaDateLine.candidates reading = [] := by
  have lo : 1325203200000000000 ≤ reading.ticks := h.1
  have hi : reading.ticks < 1325289600000000000 := h.2
  let before : Segment := ⟨unix 1325116800, unix 1325239200, Offset.ofSeconds (-36000)⟩
  let after : Segment := ⟨unix 1325239200, unix 1325462400, Offset.ofSeconds 50400⟩
  have left : (before.offset.toLocal before.start).ticks ≤ reading.ticks := by
    change 1325080800000000000 ≤ reading.ticks
    omega
  have right : reading.ticks < (after.offset.toLocal after.stop).ticks := by
    change reading.ticks < 1325512800000000000
    omega
  have gap := (Segment.transition_gap_iff (before := before) (after := after) rfl left right).mpr
    (show 1325203200000000000 ≤ reading.ticks ∧ reading.ticks < 1325289600000000000 from ⟨lo, hi⟩)
  have absent (segment : Segment) (h : ¬ segment.ContainsWall reading) :
      segment.candidate? reading = none :=
    ite_eq_right (mt Segment.translated_contains_iff.mpr h)
  change [before, after].filterMap (·.candidate? reading) = []
  simp [absent before gap.1, absent after gap.2]

theorem not_previousDayRealized_apia : ¬ PreviousDayRealized apiaDateLine := by
  intro h
  have thursday : DayRealized apiaDateLine 15337 :=
    ⟨midnight 15337, by unfold OnDay; decide +kernel, by decide +kernel⟩
  have saturday : DayRealized apiaDateLine 15339 :=
    ⟨midnight 15339, by unfold OnDay; decide +kernel, by decide +kernel⟩
  obtain ⟨reading, friday, existsCandidate⟩ := h 15339 thursday saturday
  exact existsCandidate (apia_skipped_friday reading friday)

/-! ## M17, M18, M19, M20, M49, M57. Size and granularity of offsets -/

def WithinOneHour (left right : Rules) : Prop :=
  ∀ time difference, wallDifference left right time = some difference →
    -nanos 3600 ≤ difference ∧ difference ≤ nanos 3600

theorem withinOneHour_fixedNeighbors (base : Int) :
    WithinOneHour (fixed (base + 3600)) (fixed base) := by
  intro time difference h
  rw [wallDifference_eq_offsetDifference (l := Offset.ofSeconds (base + 3600))
    (r := Offset.ofSeconds base) rfl rfl] at h
  have hd := Option.some.inj h
  change (base + 3600) * 1000000000 - base * 1000000000 = difference at hd
  change -3600000000000 ≤ difference ∧ difference ≤ 3600000000000
  omega

def shanghai2025 : Rules := bounded 1735689600 1767225600 28800 [] (by decide +kernel)
def kabul2025 : Rules := bounded 1735689600 1767225600 16200 [] (by decide +kernel)
def apia2025 : Rules := bounded 1735689600 1767225600 46800 [] (by decide +kernel)
def pagoPago2025 : Rules := bounded 1735689600 1767225600 (-39600) [] (by decide +kernel)
def kolkata2025 : Rules := bounded 1735689600 1767225600 19800 [] (by decide +kernel)
def paris1910 : Rules := bounded (-1893456000) (-1861920000) 561 [] (by decide +kernel)

def january2025 : UnixTime := unix 1736899200
def july2025 : UnixTime := unix 1752537600

theorem neighboring_offsets :
    wallDifference shanghai2025 kabul2025 january2025 = some (nanos 12600) ∧
    wallDifference apia2025 pagoPago2025 january2025 = some nanosecondsPerDay := by
  decide +kernel

theorem not_withinOneHour_neighbors :
    ¬ WithinOneHour shanghai2025 kabul2025 ∧ ¬ WithinOneHour apia2025 pagoPago2025 := by
  exact ⟨fun h => (by decide +kernel : ¬ nanos 12600 ≤ nanos 3600)
      (h _ _ neighboring_offsets.1).2,
    fun h => (by decide +kernel : ¬ nanosecondsPerDay ≤ nanos 3600)
      (h _ _ neighboring_offsets.2).2⟩

/-- Grid step and differences are in nanoseconds. -/
def DifferenceOnGrid (step : Int) (left right : Rules) : Prop :=
  ∀ time difference, wallDifference left right time = some difference → step ∣ difference

theorem differenceOnGrid_fixed (step left right : Int) :
    DifferenceOnGrid step (.fixed ⟨step * left⟩) (.fixed ⟨step * right⟩) := by
  intro time difference h
  rw [wallDifference_eq_offsetDifference (l := ⟨step * left⟩) (r := ⟨step * right⟩) rfl rfl] at h
  exact ⟨left - right, (Option.some.inj h).symm.trans (Int.mul_sub ..).symm⟩

theorem kathmandu_kolkata_difference :
    wallDifference kathmandu2025 kolkata2025 january2025 = some (nanos 900) := by
  decide +kernel

theorem not_halfHourOrHourGrid_kathmandu_kolkata :
    ¬ DifferenceOnGrid (nanos 1800) kathmandu2025 kolkata2025 ∧
    ¬ DifferenceOnGrid (nanos 3600) kathmandu2025 kolkata2025 :=
  ⟨fun h => (by decide +kernel : ¬ nanos 1800 ∣ nanos 900)
      (h _ _ kathmandu_kolkata_difference),
    fun h => (by decide +kernel : ¬ nanos 3600 ∣ nanos 900)
      (h _ _ kathmandu_kolkata_difference)⟩

theorem paris1910_difference :
    wallDifference paris1910 (fixed 0) (unix (-1893456000)) = some (nanos 561) := by
  decide +kernel

theorem not_quarterHourGrid_paris :
    ¬ DifferenceOnGrid (nanos 900) paris1910 (fixed 0) :=
  fun h => (by decide +kernel : ¬ nanos 900 ∣ nanos 561) (h _ _ paris1910_difference)

theorem kathmandu2025_fromUTC :
    wallDifference kathmandu2025 (fixed 0) january2025 = some (nanos 20700) := by
  decide +kernel

theorem not_hourGrid_kathmandu : ¬ DifferenceOnGrid (nanos 3600) kathmandu2025 (fixed 0) :=
  fun h => (by decide +kernel : ¬ nanos 3600 ∣ nanos 20700) (h _ _ kathmandu2025_fromUTC)

/-- A segment carries a whole-second offset exactly when its nanoseconds lie
    on the one-second grid. The premise covers fixed rules as well. -/
def WholeSecondOffsets (rules : Rules) : Prop :=
  ∀ time offset, rules.offsetAt? time = some offset → nanos 1 ∣ offset.nanoseconds

theorem wholeSecondOffsets_fixedSeconds (seconds : Int) : WholeSecondOffsets (fixed seconds) := by
  intro time offset h
  have hOffset : Offset.ofSeconds seconds = offset := Option.some.inj h
  rw [← hOffset]
  exact ⟨seconds, Int.mul_comm ..⟩

theorem not_wholeSecondOffsets_subsecondModel : ¬ WholeSecondOffsets (.fixed ⟨500000000⟩) :=
  fun h => (by decide +kernel : ¬ nanos 1 ∣ (500000000 : Int)) (h (unix 0) ⟨500000000⟩ rfl)

def kathmandu1985 : PolicySchedule :=
  ⟨"Asia/Kathmandu", ⟨504835200⟩, ⟨505008000⟩, ⟨19800, 0⟩,
    [⟨⟨504901800⟩, ⟨20700, 0⟩⟩], by decide +kernel⟩

theorem kathmandu_standard_offsets_change :
    kathmandu1985.policyAt? (unix 504901799) = some ⟨19800, 0⟩ ∧
    kathmandu1985.policyAt? (unix 504901800) = some ⟨20700, 0⟩ ∧
    wallDifference kathmandu1985.namedZone.rules (fixed 0) (unix 504901799) =
      some (nanos 19800) ∧
    wallDifference kathmandu1985.namedZone.rules (fixed 0) (unix 504901800) =
      some (nanos 20700) := by decide +kernel

theorem not_constantWallDifference_kathmandu_standard :
    ¬ ConstantWallDifference kathmandu1985.namedZone.rules (fixed 0) :=
  not_constantWallDifference_of_samples kathmandu_standard_offsets_change.2.2.1
    kathmandu_standard_offsets_change.2.2.2 (by decide +kernel)

/-! ## M29. Offset transitions during business hours -/

def InBusinessHours (reading : CivilReading) : Prop :=
  nanos (9 * 3600) ≤ reading.nanosecondsOfDay ∧ reading.nanosecondsOfDay < nanos (17 * 3600)

instance (reading : CivilReading) : Decidable (InBusinessHours reading) :=
  inferInstanceAs (Decidable (_ ∧ _))

def NoBusinessHourCut (rules : Rules) : Prop :=
  let localCuts := (cuts rules).filterMap fun instant => do
    let jump ← offsetJump rules instant
    if jump = 0 then none else cutBefore rules instant
  localCuts.all (fun reading => decide (¬ InBusinessHours reading)) = true

def nightCuts : Rules := bounded 0 172800 0 [(7200, 3600), (93600, 0)] (by decide +kernel)

theorem noBusinessHourCut_nightCuts : NoBusinessHourCut nightCuts := by
  unfold NoBusinessHourCut
  decide +kernel

def brussels1918 : Rules :=
  bounded (-1613952000) (-1613692800) 3600 [(-1613826000, 0)] (by decide +kernel)

def khartoum2000 : Rules :=
  bounded 947808000 948067200 7200 [(947930400, 10800)] (by decide +kernel)

theorem brussels_businessHour_fold :
    cutBefore brussels1918 (unix (-1613826000)) = some (civil 1918 11 11 43200) ∧
    (civil 1918 11 11 43200).date.toEpochDay? = some (-18679) ∧ weekdayIndex (-18679) = 0 ∧
    brussels1918.civilCandidates? (civil 1918 11 11 41400) =
      some [unix (-1613827800), unix (-1613824200)] ∧
    ¬ NoBusinessHourCut brussels1918 := by
  unfold NoBusinessHourCut
  decide +kernel

theorem khartoum_businessHour_gap :
    cutBefore khartoum2000 (unix 947930400) = some (civil 2000 1 15 43200) ∧
    (civil 2000 1 15 43200).date.toEpochDay? = some 10971 ∧ weekdayIndex 10971 = 5 ∧
    khartoum2000.civilCandidates? (civil 2000 1 15 45000) = some [] ∧
    ¬ NoBusinessHourCut khartoum2000 := by
  unfold NoBusinessHourCut
  decide +kernel

/-! ## M56. Counting keys, distinct offsets, and ideal bands -/

def AtMost24 {Key : Type} [BEq Key] (rows : List (Key × Int)) : Prop :=
  (rows.map Prod.fst).eraseDups.length ≤ 24 ∧ (rows.map Prod.snd).eraseDups.length ≤ 24

/-- 24 equally spaced 15-degree bands. Each has one identifier and one
    distinct integer-hour offset from UTC. -/
def idealBands : List (Nat × Int) :=
  (List.range 24).map fun n => (n, (Int.ofNat n - 12) * 3600)

theorem atMost24_idealBands :
    AtMost24 idealBands ∧ (idealBands.map Prod.fst).eraseDups.length = 24 ∧
    (idealBands.map Prod.snd).eraseDups.length = 24 := by
  unfold AtMost24
  decide +kernel

-- Every key in zone1970.tab, grouped by its offset in seconds at january2025.
def iana2025bOffsets : List (Int × List String) := [
  (-39600, [
    "Pacific/Pago_Pago", "Pacific/Niue"]),
  (-36000, [
    "Pacific/Rarotonga", "Pacific/Tahiti", "America/Adak",
    "Pacific/Honolulu"]),
  (-34200, [
    "Pacific/Marquesas"]),
  (-32400, [
    "Pacific/Gambier", "America/Anchorage", "America/Juneau",
    "America/Sitka", "America/Metlakatla", "America/Yakutat",
    "America/Nome"]),
  (-28800, [
    "America/Vancouver", "America/Tijuana", "Pacific/Pitcairn",
    "America/Los_Angeles"]),
  (-25200, [
    "America/Edmonton", "America/Cambridge_Bay", "America/Inuvik",
    "America/Dawson_Creek", "America/Fort_Nelson", "America/Whitehorse",
    "America/Dawson", "America/Ciudad_Juarez", "America/Mazatlan",
    "America/Hermosillo", "America/Denver", "America/Boise",
    "America/Phoenix"]),
  (-21600, [
    "America/Belize", "America/Winnipeg", "America/Resolute",
    "America/Rankin_Inlet", "America/Regina", "America/Swift_Current",
    "America/Costa_Rica", "Pacific/Galapagos", "America/Guatemala",
    "America/Tegucigalpa", "America/Mexico_City", "America/Merida",
    "America/Monterrey", "America/Matamoros", "America/Chihuahua",
    "America/Ojinaga", "America/Bahia_Banderas", "America/Managua",
    "America/El_Salvador", "America/Chicago", "America/Indiana/Tell_City",
    "America/Indiana/Knox", "America/Menominee", "America/North_Dakota/Center",
    "America/North_Dakota/New_Salem", "America/North_Dakota/Beulah"]),
  (-18000, [
    "America/Eirunepe", "America/Rio_Branco", "America/Toronto",
    "America/Iqaluit", "Pacific/Easter", "America/Bogota",
    "America/Havana", "America/Guayaquil", "America/Port-au-Prince",
    "America/Jamaica", "America/Cancun", "America/Panama",
    "America/Lima", "America/Grand_Turk", "America/New_York",
    "America/Detroit", "America/Kentucky/Louisville", "America/Kentucky/Monticello",
    "America/Indiana/Indianapolis", "America/Indiana/Vincennes", "America/Indiana/Winamac",
    "America/Indiana/Marengo", "America/Indiana/Petersburg", "America/Indiana/Vevay"]),
  (-14400, [
    "America/Barbados", "Atlantic/Bermuda", "America/La_Paz",
    "America/Campo_Grande", "America/Cuiaba", "America/Porto_Velho",
    "America/Boa_Vista", "America/Manaus", "America/Halifax",
    "America/Glace_Bay", "America/Moncton", "America/Goose_Bay",
    "America/Santo_Domingo", "America/Thule", "America/Guyana",
    "America/Martinique", "America/Puerto_Rico", "America/Caracas"]),
  (-12600, [
    "America/St_Johns"]),
  (-10800, [
    "Antarctica/Palmer", "Antarctica/Rothera", "America/Argentina/Buenos_Aires",
    "America/Argentina/Cordoba", "America/Argentina/Salta", "America/Argentina/Jujuy",
    "America/Argentina/Tucuman", "America/Argentina/Catamarca", "America/Argentina/La_Rioja",
    "America/Argentina/San_Juan", "America/Argentina/Mendoza", "America/Argentina/San_Luis",
    "America/Argentina/Rio_Gallegos", "America/Argentina/Ushuaia", "America/Belem",
    "America/Fortaleza", "America/Recife", "America/Araguaina",
    "America/Maceio", "America/Bahia", "America/Sao_Paulo",
    "America/Santarem", "America/Santiago", "America/Coyhaique",
    "America/Punta_Arenas", "Atlantic/Stanley", "America/Cayenne",
    "America/Miquelon", "America/Asuncion", "America/Paramaribo",
    "America/Montevideo"]),
  (-7200, [
    "America/Noronha", "America/Nuuk", "America/Scoresbysund",
    "Atlantic/South_Georgia"]),
  (-3600, [
    "Atlantic/Cape_Verde", "Atlantic/Azores"]),
  (0, [
    "Antarctica/Troll", "Africa/Abidjan", "Atlantic/Canary",
    "Atlantic/Faroe", "Europe/London", "America/Danmarkshavn",
    "Africa/Bissau", "Europe/Dublin", "Africa/Monrovia",
    "Europe/Lisbon", "Atlantic/Madeira", "Africa/Sao_Tome"]),
  (3600, [
    "Europe/Andorra", "Europe/Tirane", "Europe/Vienna",
    "Europe/Brussels", "Europe/Zurich", "Europe/Prague",
    "Europe/Berlin", "Africa/Algiers", "Africa/El_Aaiun",
    "Europe/Madrid", "Africa/Ceuta", "Europe/Paris",
    "Europe/Gibraltar", "Europe/Budapest", "Europe/Rome",
    "Africa/Casablanca", "Europe/Malta", "Africa/Lagos",
    "Europe/Warsaw", "Europe/Belgrade", "Africa/Ndjamena",
    "Africa/Tunis"]),
  (7200, [
    "Europe/Sofia", "Asia/Nicosia", "Asia/Famagusta",
    "Europe/Tallinn", "Africa/Cairo", "Europe/Helsinki",
    "Europe/Athens", "Asia/Jerusalem", "Asia/Beirut",
    "Europe/Vilnius", "Europe/Riga", "Africa/Tripoli",
    "Europe/Chisinau", "Africa/Maputo", "Africa/Windhoek",
    "Asia/Gaza", "Asia/Hebron", "Europe/Bucharest",
    "Europe/Kaliningrad", "Africa/Khartoum", "Africa/Juba",
    "Europe/Kyiv", "Africa/Johannesburg"]),
  (10800, [
    "Europe/Minsk", "Asia/Baghdad", "Asia/Amman",
    "Africa/Nairobi", "Asia/Qatar", "Europe/Moscow",
    "Europe/Simferopol", "Europe/Kirov", "Europe/Volgograd",
    "Asia/Riyadh", "Asia/Damascus", "Europe/Istanbul"]),
  (12600, [
    "Asia/Tehran"]),
  (14400, [
    "Asia/Dubai", "Asia/Yerevan", "Asia/Baku",
    "Asia/Tbilisi", "Indian/Mauritius", "Europe/Astrakhan",
    "Europe/Saratov", "Europe/Ulyanovsk", "Europe/Samara"]),
  (16200, [
    "Asia/Kabul"]),
  (18000, [
    "Antarctica/Mawson", "Antarctica/Vostok", "Asia/Almaty",
    "Asia/Qyzylorda", "Asia/Qostanay", "Asia/Aqtobe",
    "Asia/Aqtau", "Asia/Atyrau", "Asia/Oral",
    "Indian/Maldives", "Asia/Karachi", "Asia/Yekaterinburg",
    "Asia/Dushanbe", "Asia/Ashgabat", "Asia/Samarkand",
    "Asia/Tashkent"]),
  (19800, [
    "Asia/Kolkata", "Asia/Colombo"]),
  (20700, [
    "Asia/Kathmandu"]),
  (21600, [
    "Asia/Dhaka", "Asia/Thimphu", "Asia/Urumqi",
    "Indian/Chagos", "Asia/Bishkek", "Asia/Omsk"]),
  (23400, [
    "Asia/Yangon"]),
  (25200, [
    "Antarctica/Davis", "Asia/Jakarta", "Asia/Pontianak",
    "Asia/Hovd", "Asia/Novosibirsk", "Asia/Barnaul",
    "Asia/Tomsk", "Asia/Novokuznetsk", "Asia/Krasnoyarsk",
    "Asia/Bangkok", "Asia/Ho_Chi_Minh"]),
  (28800, [
    "Antarctica/Casey", "Australia/Perth", "Asia/Shanghai",
    "Asia/Hong_Kong", "Asia/Makassar", "Asia/Ulaanbaatar",
    "Asia/Macau", "Asia/Kuching", "Asia/Manila",
    "Asia/Irkutsk", "Asia/Singapore", "Asia/Taipei"]),
  (31500, [
    "Australia/Eucla"]),
  (32400, [
    "Asia/Jayapura", "Asia/Tokyo", "Asia/Pyongyang",
    "Asia/Seoul", "Pacific/Palau", "Asia/Chita",
    "Asia/Yakutsk", "Asia/Khandyga", "Asia/Dili"]),
  (34200, [
    "Australia/Darwin"]),
  (36000, [
    "Australia/Brisbane", "Australia/Lindeman", "Pacific/Guam",
    "Pacific/Port_Moresby", "Asia/Vladivostok", "Asia/Ust-Nera"]),
  (37800, [
    "Australia/Broken_Hill", "Australia/Adelaide"]),
  (39600, [
    "Australia/Lord_Howe", "Antarctica/Macquarie", "Australia/Hobart",
    "Australia/Melbourne", "Australia/Sydney", "Pacific/Kosrae",
    "Pacific/Noumea", "Pacific/Bougainville", "Asia/Magadan",
    "Asia/Sakhalin", "Asia/Srednekolymsk", "Pacific/Guadalcanal",
    "Pacific/Efate"]),
  (43200, [
    "Pacific/Fiji", "Pacific/Tarawa", "Pacific/Kwajalein",
    "Pacific/Norfolk", "Pacific/Nauru", "Asia/Kamchatka",
    "Asia/Anadyr"]),
  (46800, [
    "Pacific/Kanton", "Pacific/Auckland", "Pacific/Fakaofo",
    "Pacific/Tongatapu", "Pacific/Apia"]),
  (49500, [
    "Pacific/Chatham"]),
  (50400, [
    "Pacific/Kiritimati"]),
]

def iana2025bJanuary : List (String × Int) :=
  iana2025bOffsets.flatMap fun (offset, keys) => keys.map (·, offset)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem iana2025b_zone_counts :
    iana2025bJanuary.length = 312 ∧
    (iana2025bJanuary.map Prod.fst).eraseDups.length = 312 ∧
    (iana2025bJanuary.map Prod.snd).eraseDups.length = 37 ∧
    ¬ AtMost24 iana2025bJanuary := by
  unfold AtMost24
  decide +kernel

/-! ## M59. Signed saving, effective change, and decomposition -/

def ZeroOrPositiveHourSaving (policies : List OffsetPolicy) : Prop :=
  policies.all (fun policy => policy.savingSeconds == 0 || policy.savingSeconds == 3600) = true

def policies (schedule : PolicySchedule) : List OffsetPolicy :=
  schedule.initial :: schedule.changes.map PolicyChange.after

def hourSavingModel (base : Int) : List OffsetPolicy := [⟨base, 0⟩, ⟨base, 3600⟩]

theorem zeroOrPositiveHourSaving_hourSavingModel (base : Int) :
    ZeroOrPositiveHourSaving (hourSavingModel base) := by
  rfl


def dublinPolicy2025 : PolicySchedule :=
  ⟨"Europe/Dublin", ⟨1735689600⟩, ⟨1767225600⟩, ⟨3600, -3600⟩,
    [⟨⟨1743296400⟩, ⟨3600, 0⟩⟩, ⟨⟨1761440400⟩, ⟨3600, -3600⟩⟩], by decide +kernel⟩

theorem lordHowe_halfHourSaving :
    lordHowePolicy2025.policyAt? (unix 1759591799) = some ⟨37800, 0⟩ ∧
    lordHowePolicy2025.policyAt? (unix 1759591800) = some ⟨37800, 1800⟩ ∧
    offsetJump lordHowePolicy2025.namedZone.rules (unix 1759591800) = some (nanos 1800) ∧
    ¬ ZeroOrPositiveHourSaving (policies lordHowePolicy2025) := by
  unfold ZeroOrPositiveHourSaving
  decide +kernel

theorem dublin_negativeSaving :
    dublinPolicy2025.policyAt? january2025 = some ⟨3600, -3600⟩ ∧
    dublinPolicy2025.policyAt? july2025 = some ⟨3600, 0⟩ ∧
    offsetJump dublinPolicy2025.namedZone.rules (unix 1743296400) = some (nanos 3600) ∧
    ¬ ZeroOrPositiveHourSaving (policies dublinPolicy2025) := by
  unfold ZeroOrPositiveHourSaving
  decide +kernel

def TotalDeterminesPolicy (admitted : OffsetPolicy → Prop) : Prop :=
  ∀ first second, admitted first → admitted second →
    first.totalSeconds = second.totalSeconds → first = second

theorem totalDeterminesPolicy_fixedBase (base : Int) :
    TotalDeterminesPolicy (fun policy => policy.baseSeconds = base) := by
  rintro ⟨_, first⟩ ⟨_, second⟩ rfl rfl h
  have equal : first = second := Int.add_left_cancel h
  rw [equal]

def dublinPolicy1968 : PolicySchedule :=
  ⟨"Europe/Dublin", ⟨-37324800⟩, ⟨-37152000⟩, ⟨0, 3600⟩,
    [⟨⟨-37242000⟩, ⟨3600, 0⟩⟩], by decide +kernel⟩

theorem dublin_equalTotal_policyCut :
    dublinPolicy1968.policyAt? (unix (-37242001)) = some ⟨0, 3600⟩ ∧
    dublinPolicy1968.policyAt? (unix (-37242000)) = some ⟨3600, 0⟩ ∧
    offsetJump dublinPolicy1968.namedZone.rules (unix (-37242000)) = some 0 := by decide +kernel

theorem not_totalDeterminesPolicy_dublin :
    ¬ TotalDeterminesPolicy (· ∈ policies dublinPolicy1968) := by
  intro h
  exact (by decide +kernel : (⟨0, 3600⟩ : OffsetPolicy) ≠ ⟨3600, 0⟩)
    (h ⟨0, 3600⟩ ⟨3600, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- In a catalog of observed pairs, a raw daylight flag determines
    the signed saving in seconds exactly when no flag has two different savings. -/
def FlagDeterminesSaving (samples : List (Bool × Int)) : Prop :=
  ∀ first ∈ samples, ∀ second ∈ samples, first.1 = second.1 → first.2 = second.2

theorem flagDeterminesSaving_hourSavingModel :
    FlagDeterminesSaving [(false, 0), (true, 3600)] := by
  intro first hf second hs flag
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hs
  rcases hf with rfl | rfl <;> rcases hs with rfl | rfl <;> simp_all

-- Both active raw flags are true in the compiled 2025b profile. The signed
-- component in each pair comes from the corresponding IANA source policy.
theorem not_flagDeterminesSaving_lordHowe_dublin :
    ¬ FlagDeterminesSaving [(true, 1800), (true, -3600)] := by
  intro h
  exact (by decide +kernel : (1800 : Int) ≠ -3600)
    (h (true, 1800) (by simp) (true, -3600) (by simp) rfl)

/-! ## M60. Identifying a zone from a simultaneous UTC and wall observation -/

def KeysIdentifiedAt {Key : Type} (zones : Key → Rules) (time : UnixTime) : Prop :=
  ∀ first second reading, (zones first).toLocal? time = some reading →
    (zones second).toLocal? time = some reading → first = second

/-- A two-key catalog with a distinct fixed offset for each key. -/
def twoFixedZones (key : Bool) : Rules := if key then fixed 3600 else fixed 0

theorem keysIdentifiedAt_twoFixedZones (time : UnixTime) :
    KeysIdentifiedAt twoFixedZones time := by
  intro first second reading hf hs
  cases first <;> cases second
  · rfl
  · have equal := congrArg (Option.map (·.ticks)) (hf.trans hs.symm)
    change some (time.ticks + 0) = some (time.ticks + 3600000000000) at equal
    have h := Option.some.inj equal
    omega
  · have equal := congrArg (Option.map (·.ticks)) (hf.trans hs.symm)
    change some (time.ticks + 3600000000000) = some (time.ticks + 0) at equal
    have h := Option.some.inj equal
    omega
  · rfl

def denver2025 : Rules :=
  bounded 1735689600 1767225600 (-25200) [(1741510800, -21600), (1762070400, -25200)]
    (by decide +kernel)

def phoenix2025 : Rules :=
  bounded 1735689600 1767225600 (-25200) [] (by decide +kernel)

/-- False is the Denver key, true the Phoenix key. -/
def mountainZones (key : Bool) : Rules := if key then phoenix2025 else denver2025

theorem denver_phoenix_winter_summer :
    denver2025.toLocal? january2025 = some (wall (1736899200 - 25200)) ∧
    phoenix2025.toLocal? january2025 = some (wall (1736899200 - 25200)) ∧
    denver2025.toLocal? july2025 = some (wall (1752537600 - 21600)) ∧
    phoenix2025.toLocal? july2025 = some (wall (1752537600 - 25200)) ∧
    wallDifference denver2025 phoenix2025 july2025 = some (nanos 3600) := by decide +kernel

theorem not_keysIdentifiedAt_denver_phoenix : ¬ KeysIdentifiedAt mountainZones january2025 := by
  intro h
  exact Bool.false_ne_true (h false true _ denver_phoenix_winter_summer.1
    denver_phoenix_winter_summer.2.1)

/-- The difference of reported readings with a skew in each clock, in common units. -/
def reportedDifference (offset localSkew utcSkew : Int) : Int := offset + localSkew - utcSkew

theorem reportedDifference_unskewed (offset : Int) : reportedDifference offset 0 0 = offset := by
  simp [reportedDifference]

-- Invented seconds-valued readings illustrating the observation equation.
theorem reportedDifference_skew_ambiguity :
    reportedDifference 3600 0 0 = reportedDifference 0 3600 0 ∧ (3600 : Int) ≠ 0 := by
  decide +kernel

/-! ## M69. Which wall fields identify a nominal instant? -/

def Observes (rules : Rules) (accept : WallTime → Prop) (time : UnixTime) : Prop :=
  ∃ reading, rules.toLocal? time = some reading ∧ accept reading

def IdentifiesInstant (rules : Rules) (accept : WallTime → Prop) : Prop :=
  ∃ time, Observes rules accept time ∧ ∀ other, Observes rules accept other → other = time

theorem identifiesInstant_fixed (offset : Offset) (reading : WallTime) :
    IdentifiesInstant (.fixed offset) (· = reading) := by
  refine ⟨offset.fromLocal reading, ⟨reading, ?_, rfl⟩, ?_⟩
  · simp [Rules.toLocal?, Rules.offsetAt?]
  · rintro other ⟨_, h, rfl⟩
    exact (List.mem_singleton.mp (Rules.mem_candidates_iff.mpr h))

theorem not_identifiesInstant_of_two {rules : Rules} {accept : WallTime → Prop}
    {first second : UnixTime} (a : Observes rules accept first) (b : Observes rules accept second)
    (different : first ≠ second) : ¬ IdentifiesInstant rules accept := by
  rintro ⟨_, _, unique⟩
  exact different ((unique _ a).trans (unique _ b).symm)

theorem observes_date_fixed_iff (offset : Offset) (day : Int) (time : UnixTime) :
    Observes (.fixed offset) (OnDay day) time ↔
      (offset.fromLocal (midnight day)).ticks ≤ time.ticks ∧
      time.ticks < (offset.fromLocal (midnight (day + 1))).ticks := by
  simp [Observes, Rules.toLocal?, Rules.offsetAt?, OnDay, Offset.toLocal, Offset.fromLocal]
  omega

/-- The within-day nanoseconds alone, with the date omitted. -/
def AtTimeOfDay (nanoseconds : Int) (reading : WallTime) : Prop :=
  reading.ticks % nanosecondsPerDay = nanoseconds

theorem not_identifiesInstant_newYork_date :
    ¬ IdentifiesInstant newYork2025 (OnDay 20103) := by
  refine not_identifiesInstant_of_two (first := unix 1736917200) (second := unix 1736960400)
    ⟨wall 1736899200, by decide +kernel, ?_⟩
    ⟨wall 1736942400, by decide +kernel, ?_⟩ (by decide +kernel) <;>
    unfold OnDay <;> decide +kernel

theorem not_identifiesInstant_newYork_timeOfDay :
    ¬ IdentifiesInstant newYork2025 (AtTimeOfDay 0) := by
  refine not_identifiesInstant_of_two (first := unix 1736917200) (second := unix 1737003600)
    ⟨midnight 20103, by decide +kernel, ?_⟩
    ⟨midnight 20104, by decide +kernel, ?_⟩ (by decide +kernel) <;>
    unfold AtTimeOfDay <;> decide +kernel

def newYorkGap : WallTime := wall (20156 * 86400 + 7200)
def newYorkFold : WallTime := wall (20394 * 86400 + 3600)

theorem newYork_gap_fold_candidates :
    newYork2025.candidates newYorkGap = [] ∧
    newYork2025.candidates newYorkFold = [unix 1762059600, unix 1762063200] := by decide +kernel

theorem not_identifiesInstant_newYork_gap :
    ¬ IdentifiesInstant newYork2025 (· = newYorkGap) := by
  rintro ⟨time, ⟨reading, h, rfl⟩, _⟩
  have member := Rules.mem_candidates_iff.mpr h
  rw [newYork_gap_fold_candidates.1] at member
  exact List.not_mem_nil member

theorem not_identifiesInstant_newYork_fold :
    ¬ IdentifiesInstant newYork2025 (· = newYorkFold) :=
  not_identifiesInstant_of_two (first := unix 1762059600) (second := unix 1762063200)
    ⟨newYorkFold, by decide +kernel, rfl⟩
    ⟨newYorkFold, by decide +kernel, rfl⟩ (by decide +kernel)

end Silmaril.Numeric.DateTimeFalsehoods.Zone
