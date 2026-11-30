module

public import Silmaril.Formats.ColumnarTimestamp.Thms
public import Silmaril.Formats.ISO8601.Date.Thms
public import Silmaril.Formats.ISO8601.UTCText.Thms
public import Silmaril.Formats.PackedDateTime.Thms
public import Silmaril.Formats.RFC3339.Thms
public import Silmaril.Numeric.Gregorian.Thms
public import Silmaril.Numeric.Timestamp.Thms
public import Silmaril.Numeric.UnixRepresentation.Endpoints
public import Silmaril.Numeric.UnixRepresentation.Thms
-- These reduction bodies let the kernel check closed text and calendar vectors.
import all Batteries.Data.Except
import all Init.Data.Nat.ToString
import all Std.Time.Date.Unit.Month
import all Std.Time.Date.Unit.Year

/-! # Infinite Undo, batch W

The source pins and model domains are in `Wire-sources.md`. Coordinates in this
file are nominal Unix ticks unless explicitly described as local or relative.
-/

@[expose] public section

namespace Silmaril.DatetimeFalsehoods.Wire

set_option maxRecDepth 4096
set_option autoImplicit false

open Silmaril.Formats
open Silmaril.Numeric
open Silmaril.Numeric.Gregorian (CivilDate daysInYear yearStart)
open Silmaril.Numeric.Timestamp (TickUnit Ticks)
open Silmaril.Numeric.UnixRepresentation (CivilTime Timespec WordFormat quantize)

/-- Equal observations force equal answers on the supplied support. -/
def DeterminesOn {α β γ : Type} (supported : α → Prop) (observe : α → β)
    (answer : α → γ) : Prop :=
  ∀ ⦃a b⦄, supported a → supported b → observe a = observe b → answer a = answer b

-- F20 reuses UnixRepresentation.int32SecondsMinimum, int32SecondsMaximum and
-- int32SecondsFirstOverflow in Endpoints.lean.

/-- Positive separation on a destination grid, measured in nanoseconds. -/
abbrev AtLeastOneTick (target : TickUnit) (nanoseconds : Int) : Prop :=
  0 < nanoseconds → target.nanosecondsPerTick ≤ nanoseconds

-- F25, F26. One grid law, two choices of coarser unit.
theorem atLeastOneTick_onGrid (unit : TickUnit) (value : Ticks .utcInstant unit) :
    AtLeastOneTick unit value.denote.ticks := by
  cases unit <;> change 0 < _ → _ ≤ _ <;> simp [Ticks.denote, TickUnit.nanosecondsPerTick] <;> omega

def oneNanosecond : Ticks .utcInstant .nanosecond :=
  (⟨0, 1⟩ : Timespec .utcInstant).toTicks

theorem atLeastOneTick_ofRescale {source target : TickUnit} {value : Ticks .utcInstant source}
    {result : Ticks .utcInstant target} (converted : value.rescale target = some result) :
    AtLeastOneTick target value.denote.ticks := by
  rw [Ticks.rescale_eq_some_iff.mp converted]
  exact atLeastOneTick_onGrid target result

theorem oneNanosecond_belowCoarserGrids :
    0 < oneNanosecond.denote.ticks ∧
    ¬ AtLeastOneTick .second oneNanosecond.denote.ticks ∧
    ¬ AtLeastOneTick .millisecond oneNanosecond.denote.ticks ∧
    oneNanosecond.rescale .second = none ∧ oneNanosecond.rescale .millisecond = none := by
  decide +kernel

-- F29. Arrow is used because it supplies both seconds and milliseconds.
def arrowNanos (input : TickUnit × Int64) : Int :=
  (ColumnarTimestamp.Arrow.Metadata.decode ⟨input.1, some "UTC"⟩ input.2).denote.ticks

theorem arrowNanos_fixedUnit (unit : TickUnit) (payload : Int64) :
    arrowNanos (unit, payload) = payload.toInt * unit.nanosecondsPerTick := rfl

theorem bareCount_determinesInstant_fixedUnit (unit : TickUnit) :
    DeterminesOn (fun input => input.1 = unit) Prod.snd arrowNanos := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl rfl h
  cases h
  rfl

theorem bareCount_ambiguous :
    ¬ DeterminesOn (fun _ => True) Prod.snd arrowNanos ∧
    arrowNanos (.second, 1000) = 1000000000000 ∧ arrowNanos (.millisecond, 1000) = 1000000000 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro h
  exact (by decide +kernel : arrowNanos (.second, 1000) ≠ arrowNanos (.millisecond, 1000))
    (h (a := (.second, 1000)) (b := (.millisecond, 1000)) trivial trivial rfl)

-- F30. Observe the successful instant projection through two different wire profiles.
inductive TimestampWire where
  | parquetMillis (payload : Int64)
  | isoText (text : String)

def TimestampWire.isText : TimestampWire → Bool
  | .parquetMillis _ => false
  | .isoText _ => true

def TimestampWire.instant : TimestampWire → Option (Ticks .utcInstant .nanosecond)
  | .parquetMillis n => some ((ColumnarTimestamp.Parquet.Metadata.decode ⟨.millis, true⟩ n).denote)
  | .isoText s => (ISO8601.parse s).toOption.map (·.utcTicks)

theorem timestampWire_determined_singleFormat :
    DeterminesOn (fun wire => wire.isText = false) TimestampWire.instant id := by
  intro a b ha hb equal
  cases a <;> cases b <;> try contradiction
  rename_i left right
  have counts := congrArg Ticks.ticks (Option.some.inj equal)
  change left.toInt * 1000000 = right.toInt * 1000000 at counts
  exact congrArg TimestampWire.parquetMillis (Int64.toInt_inj.mp (by omega))

theorem timestampWire_ambiguous :
    let integer := TimestampWire.parquetMillis 0
    let text := TimestampWire.isoText "1970-01-01T00:00:00Z"
    integer.instant = some ⟨0⟩ ∧ text.instant = some ⟨0⟩ ∧
      ¬ DeterminesOn (fun wire => wire.instant.isSome) TimestampWire.instant id := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro h
  exact TimestampWire.noConfusion (h (a := .parquetMillis 0) (b := .isoText "1970-01-01T00:00:00Z")
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

-- F31. Keep the original fractional digits via RFC 3339, and compare exact
-- nominal denotations via the ISO profile on their shared ordinary domain.
def textFractionWidth (text : String) : Option Nat := do
  let value ← (RFC3339.parse text).toOption
  return (value.fraction.map (·.digits.length)).getD 0

def textNanos (text : String) : Option (Ticks .utcInstant .nanosecond) :=
  (ISO8601.parse text).toOption.map (·.utcTicks)

/-- In the exact fixed-unit writer, denotation recovers the input and therefore
    the canonical spelling and its fractional width. -/
theorem fixedWriterPrecision (unit : TickUnit) :
    DeterminesOn (fun text => ∃ value : Ticks .utcInstant unit,
      ISO8601.UTCText.format value = .ok text) textNanos textFractionWidth := by
  intro a b ha hb equal
  obtain ⟨valueA, writeA⟩ := ha
  obtain ⟨valueB, writeB⟩ := hb
  obtain ⟨parsedA, readA, _, scaleA⟩ := ISO8601.UTCText.parse_format writeA
  obtain ⟨parsedB, readB, _, scaleB⟩ := ISO8601.UTCText.parse_format writeB
  change textNanos a = textNanos b at equal
  simp [textNanos, readA, readB, Except.toOption] at equal
  have sameValue : valueA = valueB := by rw [← Option.some.injEq, ← scaleA, ← scaleB, equal]
  exact congrArg textFractionWidth (Except.ok.inj (writeA.symm.trans (sameValue ▸ writeB)))

/-- Advancing one stored count on a given grid advances by its tick width. -/
def gridStep (unit : TickUnit) (count : Int) : Int :=
  (⟨count + 1⟩ : Ticks .utcInstant unit).denote.ticks - (⟨count⟩ : Ticks .utcInstant unit).denote.ticks

theorem gridStep_fixedUnit (unit : TickUnit) (count : Int) :
    gridStep unit count = unit.nanosecondsPerTick := by
  cases unit <;> simp [gridStep, Ticks.denote, TickUnit.nanosecondsPerTick] <;> omega

theorem mixedWrittenPrecision :
    let short := "1970-01-01T00:00:00.1Z"
    let long := "1970-01-01T00:00:00.100Z"
    textNanos short = some ⟨100000000⟩ ∧ textNanos long = textNanos short ∧
    textFractionWidth short = some 1 ∧ textFractionWidth long = some 3 ∧
    ¬ DeterminesOn (fun text => (textNanos text).isSome) textNanos textFractionWidth := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  have different : textFractionWidth "1970-01-01T00:00:00.1Z" ≠
      textFractionWidth "1970-01-01T00:00:00.100Z" := by decide +kernel
  exact different (h (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem mixedColumnarPrecision :
    (¬ ∀ unit count, gridStep unit count = 1000000) ∧
    arrowNanos (.millisecond, 1) = 1000000 ∧ arrowNanos (.nanosecond, 1) = 1 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro h
  exact (by decide +kernel : gridStep .nanosecond 0 ≠ 1000000) (h .nanosecond 0)

/-- RFC 3339 (2002) retains unknown local offset evidence; its fields name UTC.
    This is a complete date with different offset evidence, distinct from `gDay`. -/
theorem zeroOffsetEvidence :
    let read := fun s => (RFC3339.parse s).map (fun v => (v.offset, v.utcMinute, v.second.val))
    read "1970-01-01T00:00:00Z" = .ok (.z, 0, 0) ∧
    read "1970-01-01T00:00:00+00:00" = .ok (.ahead 0, 0, 0) ∧
    read "1970-01-01T00:00:00-00:00" = .ok (.unknownLocal, 0, 0) ∧
    (ISO8601.parse "1970-01-01T00:00:00-00:00").map (fun _ => ()) = .error .invalidOffset := by decide +kernel

-- F34. Decode the source's fields, with the same explicit year policy in both orders.
inductive DateOrder where
  | monthFirst | dayFirst
  deriving DecidableEq

def slashDate (order : DateOrder) (fields : Nat × Nat × Nat) : Option CivilDate :=
  let (first, second, year) := fields
  let date : CivilDate := match order with
    | .monthFirst => ⟨2000 + (year : Int), first, second⟩
    | .dayFirst => ⟨2000 + (year : Int), second, first⟩
  if year < 100 ∧ date.Valid then some date else none

def slashFields? (text : String) : Option (Nat × Nat × Nat) := do
  let [a, b, '/', c, d, '/', e, f] := text.toList | none
  return (← DecimalText.parseNat [a, b], ← DecimalText.parseNat [c, d], ← DecimalText.parseNat [e, f])

theorem slashFields_determined_fixedOrder (order : DateOrder) :
    DeterminesOn (fun input => input.1 = order) Prod.snd (fun input => slashDate input.1 input.2) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl rfl h
  cases h
  rfl

theorem slashDate_rejectsSecondAsMonth (first second year : Nat) (tooLarge : 12 < second) :
    slashDate .dayFirst (first, second, year) = none := by
  have invalid : ¬ (⟨2000 + (year : Int), second, first⟩ : CivilDate).Valid :=
    fun h => Nat.not_le_of_lt tooLarge h.2.1
  simp [slashDate, invalid]

theorem slashFields_ambiguous :
    slashFields? "05/07/11" = some (5, 7, 11) ∧
    slashDate .monthFirst (5, 7, 11) = some ⟨2011, 5, 7⟩ ∧
    slashDate .dayFirst (5, 7, 11) = some ⟨2011, 7, 5⟩ ∧
    ¬ DeterminesOn (fun input => (slashDate input.1 input.2).isSome) Prod.snd
      (fun input => slashDate input.1 input.2) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  exact (by decide +kernel : slashDate .monthFirst (5, 7, 11) ≠ slashDate .dayFirst (5, 7, 11))
    (h (a := (.monthFirst, 5, 7, 11)) (b := (.dayFirst, 5, 7, 11)) (by decide +kernel) (by decide +kernel) rfl)

-- M39. The GTFS model starts after field decoding and returns nominal seconds
-- from the service-day origin, which GTFS defines as noon minus 12 hours.
def serviceSeconds (hour minute second : Nat) : Option Nat :=
  if minute < 60 ∧ second < 60 then some (hour * 3600 + minute * 60 + second) else none

def serviceTimeHH? (text : String) : Option Nat := do
  let [a, b, ':', c, d, ':', e, f] := text.toList | none
  serviceSeconds (← DecimalText.parseNat [a, b]) (← DecimalText.parseNat [c, d])
    (← DecimalText.parseNat [e, f])

abbrev OrdinaryHour (hour : Nat) : Prop := hour < 24

theorem rfc3339_ordinaryHour {text : String} {value : RFC3339.DateTime}
    (_ : RFC3339.parse text = .ok value) : OrdinaryHour value.hour.val := value.hour.isLt

theorem gtfs_extendedHour :
    RFC3339.parse "2025-01-01T24:12:34Z" = .error .invalidTime ∧
    serviceTimeHH? "24:12:34" = some 87154 ∧ ¬ OrdinaryHour 24 := by decide +kernel

-- M41, M42, M43. Fixed-offset projection with the existing civil decoder.
def display (utcSecond offsetSeconds : Int) : CivilTime :=
  CivilTime.ofTicks (⟨utcSecond + offsetSeconds⟩ : Ticks .localReading .second)

abbrev SameSecond (before after : CivilTime) : Prop := before.second = after.second

theorem sameSecond_minuteAligned (utcSecond minutes : Int) :
    SameSecond (display utcSecond (60 * minutes)) (display utcSecond 0) := by
  change (((utcSecond + 60 * minutes) * 1000000000 / 1000000000) % 86400 % 60).toNat =
    (((utcSecond + 0) * 1000000000 / 1000000000) % 86400 % 60).toNat
  congr 1
  omega

theorem parisMeanTime_changesSecond :
    display (-1893456000) 0 = ⟨⟨1910, 1, 1⟩, 0, 0, 0, 0⟩ ∧
    display (-1893456000) 561 = ⟨⟨1910, 1, 1⟩, 0, 9, 21, 0⟩ ∧
    ¬ SameSecond (display (-1893456000) 0) (display (-1893456000) 561) ∧
    (¬ ∃ minutes : Int, 60 * minutes = 561) ∧
    RFC3339.parse "1910-01-01T00:09:21+00:09:21" = .error .syntax := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  rintro ⟨minutes, equal⟩
  omega

abbrev SameYear (stored shown : Int) : Prop := stored = shown

theorem sameYear_withinGregorianYear {year day shownDay : Int}
    (stored : yearStart year ≤ day ∧ day < yearStart (year + 1))
    (shown : yearStart year ≤ shownDay ∧ shownDay < yearStart (year + 1)) :
    SameYear (CivilDate.ofEpochDay day).year (CivilDate.ofEpochDay shownDay).year :=
  (CivilDate.ofEpochDay_year_eq_iff.mpr stored).trans (CivilDate.ofEpochDay_year_eq_iff.mpr shown).symm

theorem newYork_changesYear :
    display 1735689600 0 = ⟨⟨2025, 1, 1⟩, 0, 0, 0, 0⟩ ∧
    display 1735689600 (-18000) = ⟨⟨2024, 12, 31⟩, 19, 0, 0, 0⟩ ∧
    (display 1735689600 0).date.Valid ∧ (display 1735689600 (-18000)).date.Valid ∧
    ¬ SameYear (display 1735689600 0).date.year (display 1735689600 (-18000)).date.year := by decide +kernel

abbrev AdjacentYears (stored shown : Int) : Prop := -1 ≤ shown - stored ∧ shown - stored ≤ 1

private theorem yearStart_step (year : Int) : yearStart year < yearStart (year + 1) := by
  rw [Gregorian.yearStart_succ]
  unfold daysInYear
  split <;> omega

/-- A sub-day shift moves at most one Gregorian epoch day. The adjacent days
    can reach the previous or next Gregorian year at the January boundary. -/
theorem adjacentYears_subDayOffset (utcSecond offsetSeconds : Int)
    (offset : -86400 < offsetSeconds ∧ offsetSeconds < 86400) :
    AdjacentYears (display utcSecond 0).date.year (display utcSecond offsetSeconds).date.year := by
  let day := utcSecond / 86400
  let shownDay := (utcSecond + offsetSeconds) / 86400
  change AdjacentYears
    (CivilDate.ofEpochDay (((utcSecond + 0) * 1000000000 / 1000000000) / 86400)).year
    (CivilDate.ofEpochDay (((utcSecond + offsetSeconds) * 1000000000 / 1000000000) / 86400)).year
  have storedDay : ((utcSecond + 0) * 1000000000 / 1000000000) / 86400 = day := by dsimp [day]; omega
  have localDay : ((utcSecond + offsetSeconds) * 1000000000 / 1000000000) / 86400 = shownDay := by
    dsimp [shownDay]
    omega
  rw [storedDay, localDay]
  let year := (CivilDate.ofEpochDay day).year
  have bounds : yearStart year ≤ day ∧ day < yearStart (year + 1) :=
    CivilDate.ofEpochDay_year_eq_iff.mp rfl
  have close : day - 1 ≤ shownDay ∧ shownDay ≤ day + 1 := by
    dsimp [day, shownDay]
    omega
  change AdjacentYears year (CivilDate.ofEpochDay shownDay).year
  by_cases before : shownDay < yearStart year
  · have prev : (CivilDate.ofEpochDay shownDay).year = year - 1 := by
      apply CivilDate.ofEpochDay_year_eq_iff.mpr
      have step := yearStart_step (year - 1)
      rw [show year - 1 + 1 = year by omega] at step ⊢
      omega
    rw [prev]
    unfold AdjacentYears
    omega
  · by_cases after : yearStart (year + 1) ≤ shownDay
    · have next : (CivilDate.ofEpochDay shownDay).year = year + 1 := by
        apply CivilDate.ofEpochDay_year_eq_iff.mpr
        have step := yearStart_step (year + 1)
        omega
      rw [next]
      unfold AdjacentYears
      omega
    · rw [CivilDate.ofEpochDay_year_eq_iff.mpr (show yearStart year ≤ shownDay ∧
          shownDay < yearStart (year + 1) by omega)]
      unfold AdjacentYears
      omega

/-- CLDR's Japanese era starts at Reiwa 1. Use the interval from its start through 2020. -/
def reiwaYear (epochDay : Int) : Option Int :=
  if yearStart 2019 + 120 ≤ epochDay ∧ epochDay < yearStart 2021 then
    some ((CivilDate.ofEpochDay epochDay).year - 2019 + 1)
  else none

theorem reiwaYear_changesNumeral :
    let day := yearStart 2020
    (CivilDate.ofEpochDay day).year = 2020 ∧ reiwaYear day = some 2 ∧ ¬ AdjacentYears 2020 2 := by
  decide +kernel

-- M44. Model the ECMAScript year token and its January 1 date-only slice.
-- Both profile controls use the actual RFC 3339 parser on a full timestamp.
def literalYear (chars : List Char) : Prop := chars.length = 4 ∧ chars.all Char.isDigit

def calendarYear? (chars : List Char) : Option Int :=
  match chars with
  | '+' :: digits => if digits.length = 6 then (DecimalText.parseNat digits).map Int.ofNat else none
  | '-' :: digits => do
    if digits.length ≠ 6 then none else
      let magnitude ← DecimalText.parseNat digits
      if magnitude = 0 then none else some (-(magnitude : Int))
  | digits => if digits.length = 4 then (DecimalText.parseNat digits).map Int.ofNat else none

def januaryFirstText? (text : String) : Option CivilDate := do
  let chars := text.toList
  let yearChars := chars.take (chars.length - 6)
  if chars.drop yearChars.length ≠ "-01-01".toList then none else
    let year ← calendarYear? yearChars
    return ⟨year, 1, 1⟩

theorem literalYear_width {chars : List Char} (year : literalYear chars) : chars.length = 4 := year.1

theorem expandedYear_widerThanLiteral :
    januaryFirstText? "2025-01-01" = some ⟨2025, 1, 1⟩ ∧
    (RFC3339.parse "2025-01-01T00:00:00Z").map (·.date) = .ok ⟨2025, 1, 1⟩ ∧
    januaryFirstText? "+010000-01-01" = some ⟨10000, 1, 1⟩ ∧
    "+010000".toList.length = 7 ∧ (¬ literalYear "+010000".toList) ∧
    RFC3339.parse "+010000-01-01T00:00:00Z" = .error .syntax ∧
    januaryFirstText? "-000000-01-01" = none := by
  unfold literalYear
  decide +kernel

-- M48. Gregorian validity and Python's runtime range are separate admission checks.
def PythonDate (date : CivilDate) : Prop := date.Valid ∧ 1 ≤ date.year ∧ date.year ≤ 9999

def CoversJanuaryFirst (accepts : CivilDate → Prop) : Prop :=
  ∀ year, accepts ⟨year, 1, 1⟩

theorem gregorian_coversJanuaryFirst : CoversJanuaryFirst CivilDate.Valid := by
  intro year
  simp [CivilDate.Valid, Gregorian.daysInMonth_eq]

theorem pythonDate_bounded :
    (∀ year : Int, PythonDate ⟨year, 1, 1⟩ ↔ 1 ≤ year ∧ year ≤ 9999) ∧
    ¬ CoversJanuaryFirst PythonDate ∧ ¬ PythonDate ⟨-1, 1, 1⟩ ∧ ¬ PythonDate ⟨10001, 1, 1⟩ := by
  have negative : ¬ PythonDate ⟨-1, 1, 1⟩ := fun h => (by decide : ¬ (1 : Int) ≤ -1) h.2.1
  have large : ¬ PythonDate ⟨10001, 1, 1⟩ := fun h => (by decide : ¬ (10001 : Int) ≤ 9999) h.2.2
  exact ⟨fun year => by simp [PythonDate, gregorian_coversJanuaryFirst year], fun h => negative (h (-1)),
    negative, large⟩

-- M50 and M51. Exactness and equivalence after quantization are separate properties.
def millisecondTicks (milliseconds : Int) : Ticks .utcInstant .millisecond := ⟨milliseconds⟩

def ExactInSeconds (milliseconds : Int) : Prop :=
  ∃ seconds, (millisecondTicks milliseconds).rescale .second = some seconds

theorem exactInSeconds_iff (milliseconds : Int) : ExactInSeconds milliseconds ↔ milliseconds % 1000 = 0 := by
  constructor
  · rintro ⟨⟨seconds⟩, converted⟩
    have equal := congrArg Ticks.ticks (Ticks.rescale_eq_some_iff.mp converted)
    change milliseconds * 1000000 = seconds * 1000000000 at equal
    omega
  · intro aligned
    refine ⟨⟨milliseconds / 1000⟩, Ticks.rescale_eq_some_iff.mpr ?_⟩
    apply congrArg (fun count : Int => (⟨count⟩ : Ticks .utcInstant .nanosecond))
    change milliseconds * 1000000 = milliseconds / 1000 * 1000000000
    omega

theorem secondEncoding_precisionLoss_iff (milliseconds : Int) :
    WordFormat.int64.encode (millisecondTicks milliseconds) .second = .error .precisionLoss ↔
      ¬ ExactInSeconds milliseconds := by
  rw [WordFormat.encode_exact_eq_precisionLoss_iff, exactInSeconds_iff]
  change milliseconds * 1000000 % 1000000000 ≠ 0 ↔ milliseconds % 1000 ≠ 0
  omega

def truncSeconds (milliseconds : Int) : Option (Ticks .utcInstant .second) :=
  quantize (millisecondTicks milliseconds) .second .trunc

/-- Nearest integer tick, ties toward positive infinity. All counts are
    unbounded. The public formatter applies its own year guard afterwards. -/
def nearestTick (value : Ticks .utcInstant .nanosecond) (target : TickUnit) : Ticks .utcInstant target :=
  let scale := target.nanosecondsPerTick
  ⟨(value.ticks + scale / 2) / scale⟩

def nearestSeconds (milliseconds : Int) : Ticks .utcInstant .second :=
  nearestTick (millisecondTicks milliseconds).denote .second

theorem truncSeconds_preservesAligned :
    DeterminesOn ExactInSeconds truncSeconds id := by
  intro a b ha hb h
  change some (⟨(a * 1000000).tdiv 1000000000⟩ : Ticks .utcInstant .second) =
    some ⟨(b * 1000000).tdiv 1000000000⟩ at h
  have equal := congrArg Ticks.ticks (Option.some.inj h)
  change (a * 1000000).tdiv 1000000000 = (b * 1000000).tdiv 1000000000 at equal
  have aligned (ms : Int) (onGrid : ExactInSeconds ms) : 1000000000 ∣ ms * 1000000 := by
    have residue := (exactInSeconds_iff ms).mp onGrid
    exact ⟨ms / 1000, by omega⟩
  rw [Int.tdiv_eq_ediv_of_dvd (aligned a ha), Int.tdiv_eq_ediv_of_dvd (aligned b hb)] at equal
  have residueA := (exactInSeconds_iff a).mp ha
  have residueB := (exactInSeconds_iff b).mp hb
  show a = b
  omega

theorem nearestSeconds_preservesAligned :
    DeterminesOn ExactInSeconds nearestSeconds id := by
  intro a b ha hb h
  have equal := congrArg Ticks.ticks h
  change (a * 1000000 + 500000000) / 1000000000 = (b * 1000000 + 500000000) / 1000000000 at equal
  have ha := (exactInSeconds_iff a).mp ha
  have hb := (exactInSeconds_iff b).mp hb
  show a = b
  omega

theorem truncSeconds_losesFraction :
    ¬ ExactInSeconds 1001 ∧ truncSeconds 1000 = some ⟨1⟩ ∧ truncSeconds 1001 = some ⟨1⟩ ∧
    ¬ DeterminesOn (fun _ => True) truncSeconds id := by
  refine ⟨(exactInSeconds_iff 1001).not.mpr (by decide +kernel), by decide +kernel,
    by decide +kernel, ?_⟩
  intro h
  exact (by decide +kernel : (1000 : Int) ≠ 1001) (h (a := 1000) (b := 1001) trivial trivial (by decide +kernel))

theorem subHalfSecond_losesFraction :
    ¬ ExactInSeconds 499 ∧ WordFormat.int64.encode (millisecondTicks 499) .second = .error .precisionLoss ∧
    quantize (millisecondTicks (-499)) .second .floor = some ⟨-1⟩ ∧ nearestSeconds (-499) = ⟨0⟩ ∧
    nearestSeconds 1 = ⟨0⟩ ∧ nearestSeconds 499 = ⟨0⟩ ∧
    ¬ DeterminesOn (fun ms => 0 < ms ∧ ms < 500) nearestSeconds id := by
  refine ⟨(exactInSeconds_iff 499).not.mpr (by decide +kernel), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  exact (by decide +kernel : (1 : Int) ≠ 499) (h (a := 1) (b := 499) (by decide +kernel)
    (by decide +kernel) (by decide +kernel))

theorem nearestRounding_carriesSecond :
    let value : Ticks .utcInstant .nanosecond := ⟨999600000⟩
    let stored := CivilTime.ofTicks value
    let printed := CivilTime.ofTicks (nearestTick value .millisecond)
    stored.second = 0 ∧ printed.second = 1 ∧ ¬ SameSecond stored printed := by decide +kernel

-- M52. Compact text carries the two-digit year and a date/time, with the pivot supplied independently.
def compactYear (input : Nat × String) : Option Int :=
  (PackedDateTime.Compact.parse? input.1 input.2).map (·.date.year)

theorem compactYear_roundtrip {pivot : Nat} {text : String} {value : ISO8601.LocalDateTime}
    (read : PackedDateTime.Compact.parse? pivot text = some value) :
    PackedDateTime.Compact.render? pivot value = some text ∧
    (pivot : Int) ≤ value.date.year ∧ value.date.year < (pivot : Int) + 100 := by
  have render := PackedDateTime.Compact.parse_eq_some_iff.mp read
  have supported := Classical.not_not.mp ((PackedDateTime.Compact.render_eq_none_iff pivot value).not.mp
    (by rw [render]; simp))
  exact ⟨render, supported.2.1, supported.2.2.1⟩

abbrev CommonTwoDigitYearRange (year : Int) : Prop := 1900 ≤ year ∧ year ≤ 2099

theorem compactYear_inCommonRange {pivot : Nat} {text : String} {value : ISO8601.LocalDateTime}
    (window : 1900 ≤ pivot ∧ pivot ≤ 2000)
    (read : PackedDateTime.Compact.parse? pivot text = some value) :
    CommonTwoDigitYearRange value.date.year := by
  have year := (compactYear_roundtrip read).2
  constructor <;> omega

theorem compactYear_pivotAmbiguity :
    let text := "0001010000"
    compactYear (2000, text) = some 2000 ∧ compactYear (2100, text) = some 2100 ∧
    ¬ CommonTwoDigitYearRange 2100 ∧
    (PackedDateTime.Compact.parse? 2100 text).bind (PackedDateTime.Compact.render? 2100) = some text ∧
    ¬ DeterminesOn (fun input => (compactYear input).isSome) Prod.snd compactYear := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  exact (by decide +kernel : compactYear (2000, "0001010000") ≠ compactYear (2100, "0001010000"))
    (h (a := (2000, "0001010000")) (b := (2100, "0001010000")) (by decide +kernel) (by decide +kernel) rfl)

-- M53. Use the two styles of the landed ordinal-date codec. An observation
-- of the first four chars ends before the separator or first ordinal digit.
def AcceptedOrdinal (input : ISO8601.DateStyle × String) : Prop :=
  (ISO8601.parseOrdinalDateWithStyle? input.1 input.2).isSome

def ordinalPrefix (length : Nat) (input : ISO8601.DateStyle × String) : List Char :=
  input.2.toList.take length

def ordinalStyleAtFifth (chars : List Char) : ISO8601.DateStyle :=
  if chars[4]? = some '-' then .extended else .basic

theorem ordinalStyle_decided_atFifth {input : ISO8601.DateStyle × String}
    (admitted : AcceptedOrdinal input) : ordinalStyleAtFifth (ordinalPrefix 5 input) = input.1 := by
  rcases input with ⟨style, text⟩
  unfold AcceptedOrdinal at admitted
  obtain ⟨date, parsed⟩ := Option.isSome_iff_exists.mp admitted
  have written := ISO8601.parseOrdinalDateWithStyle_eq_some_iff.mp parsed
  unfold ISO8601.renderOrdinalDateWithStyle? at written
  split at written
  · change some (String.ofList (ISO8601.Internal.ordinalChars style date)) = some text at written
    have spelling := Option.some.inj written
    subst text
    cases style <;> simp [ordinalStyleAtFifth, ordinalPrefix, ISO8601.Internal.ordinalChars,
      ISO8601.Internal.fixedDigits, ISO8601.Internal.dash]
  · contradiction

theorem ordinalPrefix5_determinesStyle : DeterminesOn AcceptedOrdinal (ordinalPrefix 5) Prod.fst := by
  intro a b ha hb h
  rw [← ordinalStyle_decided_atFifth ha, ← ordinalStyle_decided_atFifth hb, h]

theorem ordinalPrefix4_ambiguous :
    ISO8601.parseOrdinalDateWithStyle? .basic "2025001" = some ⟨2025, 1⟩ ∧
    ISO8601.parseOrdinalDateWithStyle? .extended "2025-001" = some ⟨2025, 1⟩ ∧
    ¬ DeterminesOn AcceptedOrdinal (ordinalPrefix 4) Prod.fst := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro h
  exact ISO8601.DateStyle.noConfusion (h (a := (.basic, "2025001")) (b := (.extended, "2025-001"))
    (by unfold AcceptedOrdinal; decide +kernel) (by unfold AcceptedOrdinal; decide +kernel) (by decide +kernel))

-- M54. Compose nearest-millisecond rounding with the exact UTC writer.
def roundedMillisText (text : String) : Option String := do
  let value ← textNanos text
  (ISO8601.UTCText.format (nearestTick value .millisecond)).toOption

def firstRoundedChar (text : String) : Option Char := do
  let written ← roundedMillisText text
  written.toList.head?

def CanonicalMillis (text : String) : Prop :=
  ∃ value : Ticks .utcInstant .millisecond, ISO8601.UTCText.format value = .ok text

theorem roundedMillisText_of_canonical {text : String} (canonical : CanonicalMillis text) :
    roundedMillisText text = some text := by
  obtain ⟨value, written⟩ := canonical
  obtain ⟨parsed, read, _, exactMillis⟩ := ISO8601.UTCText.parse_format written
  have equal := congrArg Ticks.ticks (Ticks.rescale_eq_some_iff.mp exactMillis)
  change parsed.utcTicks.ticks * 1 = value.ticks * 1000000 at equal
  have nearest : nearestTick parsed.utcTicks .millisecond = value := by
    cases value with
    | mk millis =>
      apply congrArg (fun count : Int => (⟨count⟩ : Ticks .utcInstant .millisecond))
      change (parsed.utcTicks.ticks + 500000) / 1000000 = millis
      change parsed.utcTicks.ticks * 1 = millis * 1000000 at equal
      omega
  simp [roundedMillisText, textNanos, read, Except.toOption, nearest, written]

theorem firstRoundedChar_determined_onGrid {length : Nat} (positive : length ≠ 0) :
    DeterminesOn CanonicalMillis (fun text => text.toList.take length) firstRoundedChar := by
  intro a b ha hb h
  have first := congrArg List.head? h
  simpa [List.head?_take, positive, firstRoundedChar, roundedMillisText_of_canonical ha,
    roundedMillisText_of_canonical hb] using first

theorem roundedYear_prefixAmbiguity :
    let low := "1999-12-31T23:59:59.9994Z"
    let high := "1999-12-31T23:59:59.9996Z"
    roundedMillisText low = some "1999-12-31T23:59:59.999Z" ∧
    roundedMillisText high = some "2000-01-01T00:00:00.000Z" ∧
    ¬ DeterminesOn (fun text => (roundedMillisText text).isSome)
      (fun text => text.toList.take 23) firstRoundedChar := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro h
  have different : firstRoundedChar "1999-12-31T23:59:59.9994Z" ≠
      firstRoundedChar "1999-12-31T23:59:59.9996Z" := by decide +kernel
  exact different (h (by decide +kernel) (by decide +kernel) (by decide +kernel))

-- M55a. The gDay fields here specify a day of the month and a known offset.
-- A candidate supplies the missing year, month and clock fields explicitly.
structure DayOfMonth where
  day : Nat
  offset : ISO8601.Offset

def xsdZDay? (text : String) : Option DayOfMonth := do
  match text.toList with
  | ['-', '-', '-', a, b, 'Z'] =>
    let day ← DecimalText.parseNat [a, b]
    if 1 ≤ day ∧ day ≤ 31 then some ⟨day, .z⟩ else none
  | _ => none

def dayCandidate (value : DayOfMonth) (year : Int) (month : Nat) :
    Option (Ticks .utcInstant .nanosecond) := do
  let reading ← (ISO8601.LocalDateTime.ofCivil ⟨year, month, value.day⟩ 0 0 0 0).toOption
  return (⟨reading, value.offset⟩ : ISO8601.OffsetDateTime).utcTicks

def gDayInstant (input : String × Int × Nat) : Option (Ticks .utcInstant .nanosecond) :=
  (xsdZDay? input.1).bind fun day => dayCandidate day input.2.1 input.2.2

theorem gDay_determined_withCompletion (year : Int) (month : Nat) :
    DeterminesOn (fun input => input.2 = (year, month)) Prod.fst gDayInstant := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl rfl h
  cases h
  rfl

theorem gDay_ambiguous :
    (xsdZDay? "---12Z").map (fun g => (g.day, g.offset)) = some (12, .z) ∧
    gDayInstant ("---12Z", 1970, 1) = some ⟨950400000000000⟩ ∧
    gDayInstant ("---12Z", 1970, 2) = some ⟨3628800000000000⟩ ∧
    (ISO8601.parse "---12Z").map (fun _ => ()) = .error .syntax ∧
    ¬ DeterminesOn (fun input => (gDayInstant input).isSome) Prod.fst gDayInstant := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  exact (by decide +kernel : gDayInstant ("---12Z", 1970, 1) ≠ gDayInstant ("---12Z", 1970, 2))
    (h (a := ("---12Z", 1970, 1)) (b := ("---12Z", 1970, 2)) (by decide +kernel) (by decide +kernel) rfl)

-- M55b. Model the source duration after lexical field extraction. The units
-- in the second component of the normalization are nominal milliseconds.
structure DurationFields where
  years : Nat
  months : Nat
  days : Nat
  hours : Nat
  minutes : Nat
  milliseconds : Nat
  deriving DecidableEq

def DurationFields.normalize (duration : DurationFields) : Nat × Nat :=
  (12 * duration.years + duration.months,
    (((24 * duration.days + duration.hours) * 60 + duration.minutes) * 60) * 1000 + duration.milliseconds)

def durationFieldBefore (suffix : Char) (chars : List Char) : Option (Nat × List Char) := do
  let (digits, rest) := chars.span Char.isDigit
  let next :: tail := rest | none
  if next = suffix then return (← DecimalText.parseNat digits, tail) else none

/-- XSD field order with every component present and seconds to exactly three
    decimal places. This slice preserves the unbounded decimal components. -/
def xsdDurationFields? (text : String) : Option DurationFields := do
  let 'P' :: rest := text.toList | none
  let (years, rest) ← durationFieldBefore 'Y' rest
  let (months, rest) ← durationFieldBefore 'M' rest
  let (days, rest) ← durationFieldBefore 'D' rest
  let 'T' :: clock := rest | none
  let (hours, clock) ← durationFieldBefore 'H' clock
  let (minutes, clock) ← durationFieldBefore 'M' clock
  let (seconds, rest) ← durationFieldBefore '.' clock
  let [a, b, c, 'S'] := rest | none
  let fraction ← DecimalText.parseNat [a, b, c]
  return ⟨years, months, days, hours, minutes, seconds * 1000 + fraction⟩

/-- On a first-of-month anchor, moving by months needs no day clipping.
    Shift in Gregorian months, then add nominal milliseconds on uniform days. -/
def durationMillisAtMonthStart (duration : DurationFields) (anchor : Int) : Option Int := do
  let (months, nominal) := duration.normalize
  let start ← (⟨anchor / 12, (anchor % 12).toNat + 1, 1⟩ : CivilDate).toEpochDay?
  let target := anchor + (months : Int)
  let finish ← (⟨target / 12, (target % 12).toNat + 1, 1⟩ : CivilDate).toEpochDay?
  return (finish - start) * 86400000 + nominal

theorem durationMillis_fixedPart {duration : DurationFields} (fixed : duration.normalize.1 = 0)
    {anchor : Int} {elapsed : Int} (calculated : durationMillisAtMonthStart duration anchor = some elapsed) :
    elapsed = duration.normalize.2 := by
  simp only [durationMillisAtMonthStart, fixed, Int.ofNat_zero, Int.add_zero] at calculated
  cases h : (⟨anchor / 12, (anchor % 12).toNat + 1, 1⟩ : CivilDate).toEpochDay? <;>
    simp_all [Option.bind]

theorem durationMillis_determined_fixedPart :
    DeterminesOn (fun input : DurationFields × Int => input.1.normalize.1 = 0 ∧
      (durationMillisAtMonthStart input.1 input.2).isSome) Prod.fst
      (fun input => durationMillisAtMonthStart input.1 input.2) := by
  rintro ⟨duration, a⟩ ⟨_, b⟩ ⟨fixed, ha⟩ ⟨_, hb⟩ rfl
  obtain ⟨elapsedA, aCalc⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨elapsedB, bCalc⟩ := Option.isSome_iff_exists.mp hb
  change durationMillisAtMonthStart duration a = durationMillisAtMonthStart duration b
  rw [aCalc, bCalc, durationMillis_fixedPart fixed aCalc, durationMillis_fixedPart fixed bCalc]

def sourceDuration : DurationFields := ⟨12, 34, 56, 78, 90, 12345⟩

theorem xsdDuration_needsAnchor :
    xsdDurationFields? "P12Y34M56DT78H90M12.345S" = some sourceDuration ∧
    sourceDuration.normalize = (178, (((59 * 24 + 7) * 60 + 30) * 60 + 12) * 1000 + 345) ∧
    durationMillisAtMonthStart sourceDuration (2000 * 12) = some (5477 * 86400000 + 27012345) ∧
    durationMillisAtMonthStart sourceDuration (2000 * 12 + 1) = some (5476 * 86400000 + 27012345) ∧
    ¬ DeterminesOn (fun input : DurationFields × Int =>
      (durationMillisAtMonthStart input.1 input.2).isSome) Prod.fst
      (fun input => durationMillisAtMonthStart input.1 input.2) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  exact (by decide +kernel : durationMillisAtMonthStart sourceDuration 24000 ≠
      durationMillisAtMonthStart sourceDuration 24001)
    (h (a := (sourceDuration, 24000)) (b := (sourceDuration, 24001)) (by decide +kernel) (by decide +kernel) rfl)

end Silmaril.DatetimeFalsehoods.Wire
