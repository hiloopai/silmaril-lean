module

public import Silmaril.Formats.W3CDateTime.Defs
public import Silmaril.Formats.ISO8601.Month.Defs
import Silmaril.Formats.ISO8601.Thms
import Silmaril.Numeric.DecimalTextProperties
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Formats.W3CDateTime.Codec
import Silmaril.Proofs.Formats.W3CDateTime.Projection
import Mathlib.Tactic.LinearCombination

public section

namespace Silmaril.Proofs.Formats.W3CDateTime

open Silmaril.Formats.W3CDateTime
open Silmaril.Formats.W3CDateTime.Internal
open Silmaril.Formats
open Silmaril.Numeric.Gregorian (CivilDate)
open Silmaril.Numeric.DecimalText (digitsValue parseNat parseNat_digits)

private theorem readDigits {digits : List Char} (valid : digits ≠ [] ∧ digits.all Char.isDigit = true) :
    parseNat digits = some (digitsValue digits) :=
  parseNat_digits _ (List.all_eq_true.mp valid.2) valid.1

theorem iso_month_overlap {context : Context} {input : String} {fields : MonthFields}
    (parsed : parse? context input = some (.month fields)) :
    ISO8601.parseMonth? input = some fields.civil := by
  obtain ⟨⟨text, digits⟩, valid, _⟩ := parse_admits.mp parsed
  have year := readDigits (digits fields.year.chars (by simp [digitFields, monthDigits]))
  have month := readDigits (digits fields.month.chars (by simp [digitFields, monthDigits]))
  rcases fields with ⟨⟨y₁, y₂, y₃, y₄⟩, ⟨m₁, m₂⟩⟩
  simp [Field4.chars, Field2.chars] at year month
  simp [ISO8601.parseMonth?, text, chars, monthChars, Field4.chars, Field2.chars,
    ISO8601.Internal.parseFixed?, year, month, MonthFields.civil, Field4.number, Field2.number,
    Value.Valid] at valid ⊢
  exact valid

private theorem iso_zone {zone : Zone} {offset : ISO8601.Offset}
    (digits : ∀ field ∈ zoneDigits zone, field ≠ [] ∧ field.all Char.isDigit = true)
    (parsed : ISO8601.Internal.parseOffset (zoneChars zone) = .ok offset) :
    offset.minutes = zone.minutes := by
  cases zone with
  | z =>
    cases Except.ok.inj parsed
    rfl
  | ahead fields =>
    have hour := readDigits (digits fields.hour.chars (by simp [zoneDigits, minuteDigits]))
    have minute := readDigits (digits fields.minute.chars (by simp [zoneDigits, minuteDigits]))
    rcases fields with ⟨⟨h₁, h₂⟩, ⟨m₁, m₂⟩⟩
    simp [Field2.chars] at hour minute
    simp [zoneChars, minuteChars, Field2.chars, ISO8601.Internal.parseOffset,
      ISO8601.Internal.parseDigits, hour, minute, bind, Except.bind] at parsed
    split at parsed
    · cases Except.ok.inj parsed
      simp [ISO8601.Offset.minutes, Zone.minutes, Field2.number, Field2.chars]
    · contradiction
  | behind fields =>
    have hour := readDigits (digits fields.hour.chars (by simp [zoneDigits, minuteDigits]))
    have minute := readDigits (digits fields.minute.chars (by simp [zoneDigits, minuteDigits]))
    rcases fields with ⟨⟨h₁, h₂⟩, ⟨m₁, m₂⟩⟩
    simp [Field2.chars] at hour minute
    simp [zoneChars, minuteChars, Field2.chars, ISO8601.Internal.parseOffset,
      ISO8601.Internal.parseDigits, hour, minute, bind, Except.bind] at parsed
    split at parsed
    · split at parsed
      · cases Except.ok.inj parsed
        simp [ISO8601.Offset.minutes, Zone.minutes, Field2.number, Field2.chars]
      · contradiction
    · contradiction

private theorem iso_complete {date : DateFields} {time : MinuteFields} {second : Field2}
    (digits : ∀ field ∈ dateDigits date ++ minuteDigits time ++ [second.chars],
      field ≠ [] ∧ field.all Char.isDigit = true) (suffix : List Char) :
    ISO8601.parse (String.ofList
        (dateChars date ++ 'T' :: (minuteChars time ++ ':' :: (second.chars ++ suffix)))) =
      (do
        let (nanos, offset) ← ISO8601.Internal.parseSuffix suffix
        let reading ← ISO8601.LocalDateTime.ofCivil date.civil time.hour.number time.minute.number
          second.number nanos
        return ⟨reading, offset⟩) := by
  have year := readDigits (digits date.month.year.chars (by simp [dateDigits, monthDigits]))
  have month := readDigits (digits date.month.month.chars (by simp [dateDigits, monthDigits]))
  have day := readDigits (digits date.day.chars (by simp [dateDigits]))
  have hour := readDigits (digits time.hour.chars (by simp [minuteDigits]))
  have minute := readDigits (digits time.minute.chars (by simp [minuteDigits]))
  have sec := readDigits (digits second.chars (by simp))
  rcases date with ⟨⟨⟨y₁, y₂, y₃, y₄⟩, ⟨m₁, m₂⟩⟩, ⟨d₁, d₂⟩⟩
  rcases time with ⟨⟨h₁, h₂⟩, ⟨i₁, i₂⟩⟩
  rcases second with ⟨s₁, s₂⟩
  simp [Field2.chars, Field4.chars] at year month day hour minute sec
  simp [ISO8601.parse, dateChars, monthChars, minuteChars, DateFields.civil,
    Field2.number, Field4.number, Field2.chars, Field4.chars, ISO8601.Internal.parseDigits,
    year, month, day, hour, minute, sec, bind, Except.bind]

private theorem iso_whole_suffix (zone : Zone) :
    ISO8601.Internal.parseSuffix (zoneChars zone) =
      (do let offset ← ISO8601.Internal.parseOffset (zoneChars zone); return (0, offset)) := by
  cases zone <;> rfl

private theorem overlap_point {value : Value} {reading : ISO8601.LocalDateTime}
    {date : DateFields} {time : MinuteFields} {zone : Zone} {offset : ISO8601.Offset}
    {second : Field2} {digits : List Char} {nanos : Nat}
    (localReading : ISO8601.LocalDateTime.ofCivil date.civil time.hour.number time.minute.number
      second.number nanos = .ok reading)
    (minutes : offset.minutes = zone.minutes)
    (cross : nanos * 10 ^ digits.length = digitsValue digits * 1000000000)
    (observed : value.observe =
      .ok (.instant ⟨utcMinuteStart reading.epochDay time zone + second.number,
        digitsValue digits, digits.length⟩)) :
    value.toUtcTicks .nanosecond = .ok (ISO8601.OffsetDateTime.utcTicks ⟨reading, offset⟩) := by
  simp only [Value.toUtcTicks, Value.toExactInstant, observed, bind, Except.bind]
  apply ticks_cross_mul.mpr
  obtain ⟨_, hour, minute, sec, fraction⟩ := ISO8601.LocalDateTime.ofCivil_eq_ok_iff.mp localReading
  have crossInt : (nanos : Int) * 10 ^ digits.length = (digitsValue digits : Int) * 1000000000 := by
    exact_mod_cast cross
  simp only [Numeric.Timestamp.Ticks.denote, Numeric.Timestamp.TickUnit.nanosecondsPerTick, Int.mul_one,
    ExactInstant.numerator, ExactInstant.denominator, ISO8601.OffsetDateTime.utcTicks,
    ISO8601.LocalDateTime.localTicks, utcMinuteStart, hour, minute, sec, fraction, minutes]
  linear_combination crossInt

private theorem iso_assemble {date : DateFields} {time : MinuteFields} {second : Field2}
    {suffix : List Char} {iso : ISO8601.OffsetDateTime}
    (parsed : (do
      let (nanos, offset) ← ISO8601.Internal.parseSuffix suffix
      let reading ← ISO8601.LocalDateTime.ofCivil date.civil time.hour.number time.minute.number
        second.number nanos
      pure (⟨reading, offset⟩ : ISO8601.OffsetDateTime)) = .ok iso) :
    ∃ nanos, ISO8601.Internal.parseSuffix suffix = .ok (nanos, iso.offset) ∧
      ISO8601.LocalDateTime.ofCivil date.civil time.hour.number time.minute.number second.number nanos =
        .ok iso.reading := by
  cases s : ISO8601.Internal.parseSuffix suffix with
  | error e => simp [s, bind, Except.bind] at parsed
  | ok result =>
    rcases result with ⟨nanos, offset⟩
    cases l : ISO8601.LocalDateTime.ofCivil date.civil time.hour.number time.minute.number second.number nanos with
    | error e => simp [s, l, bind, Except.bind] at parsed
    | ok reading =>
      simp only [s, l, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at parsed
      subst iso
      exact ⟨nanos, rfl, l⟩

private theorem iso_omitted (date : DateFields) (time : MinuteFields) (zone : Zone)
    (iso : ISO8601.OffsetDateTime) :
    ISO8601.parse (String.ofList (chars (.timed date time .omitted zone))) ≠ .ok iso := by
  rcases date with ⟨⟨⟨y₁, y₂, y₃, y₄⟩, ⟨m₁, m₂⟩⟩, ⟨d₁, d₂⟩⟩
  rcases time with ⟨⟨h₁, h₂⟩, ⟨i₁, i₂⟩⟩
  cases zone <;> simp [ISO8601.parse, chars, dateChars, monthChars, minuteChars,
    Field2.chars, Field4.chars, secondChars, zoneChars]

theorem iso_overlap {context : Context} {input : String} {value : Value} {iso : ISO8601.OffsetDateTime}
    (parsed : parse? context input = some value) (readISO : ISO8601.parse input = .ok iso) :
    value.toUtcTicks .nanosecond = .ok iso.utcTicks := by
  obtain ⟨⟨text, digits⟩, valid, _⟩ := parse_admits.mp parsed
  have textEq : input = String.ofList (chars value) := String.toList_inj.mp (by simpa using text)
  rw [textEq] at readISO
  cases value with
  | year year =>
    rcases year with ⟨y₁, y₂, y₃, y₄⟩
    simp [ISO8601.parse, chars, Field4.chars] at readISO
  | month fields =>
    rcases fields with ⟨⟨y₁, y₂, y₃, y₄⟩, ⟨m₁, m₂⟩⟩
    simp [ISO8601.parse, chars, monthChars, Field4.chars, Field2.chars] at readISO
  | date fields =>
    rcases fields with ⟨⟨⟨y₁, y₂, y₃, y₄⟩, ⟨m₁, m₂⟩⟩, ⟨d₁, d₂⟩⟩
    simp [ISO8601.parse, chars, dateChars, monthChars, Field4.chars, Field2.chars] at readISO
  | timed date time seconds zone =>
    have zoneValid : ∀ field ∈ zoneDigits zone, field ≠ [] ∧ field.all Char.isDigit = true :=
      fun field member => digits field (by simp [digitFields, member])
    cases seconds with
    | omitted => exact False.elim (iso_omitted date time zone iso readISO)
    | whole second =>
      have fields : ∀ field ∈ dateDigits date ++ minuteDigits time ++ [second.chars],
          field ≠ [] ∧ field.all Char.isDigit = true :=
        fun field member => digits field (List.mem_append_left _ (by simpa [secondDigits] using member))
      simp only [chars, secondChars, List.append_assoc, List.cons_append] at readISO
      rw [iso_complete fields] at readISO
      obtain ⟨nanos, suffix, reading⟩ := iso_assemble readISO
      rw [iso_whole_suffix] at suffix
      cases offset : ISO8601.Internal.parseOffset (zoneChars zone) with
      | error e => simp [offset, bind, Except.bind] at suffix
      | ok other =>
        simp [offset, bind, Except.bind, pure, Except.pure] at suffix
        rcases suffix with ⟨rfl, rfl⟩
        have calendar := (ISO8601.LocalDateTime.ofCivil_eq_ok_iff.mp reading).1
        have day : date.civil.toEpochDay? = some iso.reading.epochDay := by
          rw [← calendar]
          exact CivilDate.toEpochDay?_ofEpochDay _
        have empty : digitsValue [] = 0 := by simp [digitsValue, Nat.ofDigitChars_nil]
        apply overlap_point (digits := []) reading (iso_zone zoneValid offset)
        · simp [empty]
        · simpa [observeTimed, empty] using timed_observe digits valid day
    | fraction second places =>
      have fields : ∀ field ∈ dateDigits date ++ minuteDigits time ++ [second.chars],
          field ≠ [] ∧ field.all Char.isDigit = true := by
        intro field member
        apply digits
        simp only [digitFields, secondDigits, List.mem_append, List.mem_cons, List.mem_nil_iff,
          or_false] at member ⊢
        rcases member with (h | h) | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr (Or.inl h))
      have fracDigits := digits places (by simp [digitFields, secondDigits])
      simp only [chars, secondChars, List.append_assoc, List.cons_append] at readISO
      rw [iso_complete fields] at readISO
      obtain ⟨nanos, suffix, reading⟩ := iso_assemble readISO
      simp only [ISO8601.Internal.parseSuffix, span_zone places zone fracDigits.2] at suffix
      cases fraction : ISO8601.fractionNanoseconds places with
      | error e => simp [fraction, bind, Except.bind] at suffix
      | ok amount =>
        cases offset : ISO8601.Internal.parseOffset (zoneChars zone) with
        | error e => simp [fraction, offset, bind, Except.bind] at suffix
        | ok other =>
          simp [fraction, offset, bind, Except.bind, pure, Except.pure] at suffix
          rcases suffix with ⟨rfl, rfl⟩
          have cross := (ISO8601.fractionNanoseconds_eq_ok_iff.mp fraction).2.2.2
          have calendar := (ISO8601.LocalDateTime.ofCivil_eq_ok_iff.mp reading).1
          have day : date.civil.toEpochDay? = some iso.reading.epochDay := by
            rw [← calendar]
            exact CivilDate.toEpochDay?_ofEpochDay _
          exact overlap_point reading (iso_zone zoneValid offset) cross (timed_observe digits valid day)

end Silmaril.Proofs.Formats.W3CDateTime
