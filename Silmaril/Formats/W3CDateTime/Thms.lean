module

public import Silmaril.Formats.W3CDateTime.Defs
public import Silmaril.Formats.ISO8601.Month.Defs
import Silmaril.Proofs.Formats.W3CDateTime.Codec
import Silmaril.Proofs.Formats.W3CDateTime.ISOOverlap
import Silmaril.Proofs.Formats.W3CDateTime.Projection

public section

namespace Silmaril.Formats.W3CDateTime

open Numeric.Gregorian (CivilDate MonthInterval yearStart)
open Numeric.Timestamp (Ticks TickUnit)

theorem parse_eq_some_iff {context : Context} {input : String} {value : Value} :
    parse? context input = some value ↔ Admits context input value :=
  Proofs.Formats.W3CDateTime.parse_admits

theorem render_eq_some_iff {context : Context} {input : String} {value : Value} :
    render? context value = some input ↔ Admits context input value :=
  Proofs.Formats.W3CDateTime.render_admits

/-- Both round trips preserve the entire original spelling and source value. -/
theorem parse_render {context : Context} {input : String} {value : Value} :
    parse? context input = some value ↔ render? context value = some input :=
  parse_eq_some_iff.trans render_eq_some_iff.symm

theorem year_observe {year : Field4} (digits : (Value.year year).Digits) :
    (Value.year year).observe =
      .ok (.civil ⟨yearStart year.number, yearStart ((year.number : Int) + 1)⟩) :=
  Proofs.Formats.W3CDateTime.year_observe digits

/-- The year interval contains precisely the days whose Gregorian year matches. -/
theorem year_contains (year : Field4) (day : Int) :
    (⟨yearStart year.number, yearStart ((year.number : Int) + 1)⟩ : MonthInterval).Contains day ↔
      (CivilDate.ofEpochDay day).year = year.number :=
  Proofs.Formats.W3CDateTime.year_contains year day

theorem month_observe {fields : MonthFields} {bounds : MonthInterval}
    (digits : (Value.month fields).Digits) :
    (Value.month fields).observe = .ok (.civil bounds) ↔ fields.civil.interval? = some bounds :=
  Proofs.Formats.W3CDateTime.month_observe digits

theorem date_observe {fields : DateFields} {day : Int} (digits : (Value.date fields).Digits) :
    (Value.date fields).observe = .ok (.civil ⟨day, day + 1⟩) ↔
      CivilDate.ofEpochDay day = fields.civil :=
  Proofs.Formats.W3CDateTime.date_observe digits

/-- A calendar span has no UTC offset to project. -/
theorem toUtcTicks_of_civil {value : Value} {bounds : MonthInterval}
    (civil : value.observe = .ok (.civil bounds)) (unit : TickUnit) :
    value.toUtcTicks unit = .error .missingOffset := by
  simp [Value.toUtcTicks, Value.toExactInstant, civil, bind, Except.bind]

/-- A minute span does not determine a point on the UTC axis. -/
theorem toUtcTicks_of_minute {value : Value} {startSeconds : Int}
    (minute : value.observe = .ok (.minute startSeconds)) (unit : TickUnit) :
    value.toUtcTicks unit = .error .missingSecond := by
  simp [Value.toUtcTicks, Value.toExactInstant, minute, bind, Except.bind]

/-- The signed-zero spellings and Z have identical observations whenever
their supplied minute offsets are zero. Wire spelling is still preserved. -/
theorem same_offset_observe (date : DateFields) (time : MinuteFields) (seconds : Seconds)
    {left right : Zone}
    (lhs : (Value.timed date time seconds left).Digits ∧ (Value.timed date time seconds left).Valid)
    (rhs : (Value.timed date time seconds right).Digits ∧ (Value.timed date time seconds right).Valid)
    (offset : left.minutes = right.minutes) :
    (Value.timed date time seconds left).observe = (Value.timed date time seconds right).observe :=
  Proofs.Formats.W3CDateTime.same_offset_observe date time seconds lhs rhs offset

/-- A result exists exactly on the requested tick grid and has the same
nominal UTC coordinate, measured in nanoseconds. -/
theorem ExactInstant.toTicks_eq_ok_iff {value : ExactInstant} {unit : TickUnit}
    {ticks : Ticks .utcInstant unit} :
    value.toTicks unit = .ok ticks ↔ (ticks.denote.ticks : ℚ) = value.seconds * 1000000000 :=
  Proofs.Formats.W3CDateTime.ticks_denote

theorem Value.toUtcTicks_eq_ok_iff {value : Value} {unit : TickUnit}
    {ticks : Ticks .utcInstant unit} :
    value.toUtcTicks unit = .ok ticks ↔
      ∃ instant, value.observe = .ok (.instant instant) ∧
        (ticks.denote.ticks : ℚ) = instant.seconds * 1000000000 :=
  Proofs.Formats.W3CDateTime.value_ticks_denote

/-- Converting via exact nanoseconds agrees with direct conversion. -/
theorem ExactInstant.toTicks_rescale {value : ExactInstant} {nanos : Ticks .utcInstant .nanosecond}
    {unit : TickUnit} {ticks : Ticks .utcInstant unit}
    (encoded : value.toTicks .nanosecond = .ok nanos) :
    value.toTicks unit = .ok ticks ↔ nanos.rescale unit = some ticks :=
  Proofs.Formats.W3CDateTime.ticks_rescale encoded

/-- The nanosecond guard depends on the decimal value, including beyond
nine places. A long spelling on the grid can still project exactly. -/
theorem ExactInstant.nanoseconds_precisionLoss (value : ExactInstant) :
    value.toTicks .nanosecond = .error .precisionLoss ↔
      ¬ value.denominator ∣ (value.coefficient : Int) * 1000000000 :=
  Proofs.Formats.W3CDateTime.nanoseconds_precisionLoss value

/-- The W3C month form recovers the same civil fields as the ISO month decoder. -/
theorem parseMonth_overlap {context : Context} {input : String} {fields : MonthFields}
    (parsed : parse? context input = some (.month fields)) :
    ISO8601.parseMonth? input = some fields.civil :=
  Proofs.Formats.W3CDateTime.iso_month_overlap parsed

/-- On their common complete language, both parsers give the same UTC ticks. -/
theorem parseISO_overlap {context : Context} {input : String} {value : Value}
    {iso : ISO8601.OffsetDateTime}
    (parsed : parse? context input = some value) (readISO : ISO8601.parse input = .ok iso) :
    value.toUtcTicks .nanosecond = .ok iso.utcTicks :=
  Proofs.Formats.W3CDateTime.iso_overlap parsed readISO

end Silmaril.Formats.W3CDateTime
