module

public import Silmaril.Formats.W3CDateTime.Defs
import Silmaril.Numeric.Gregorian.Month.Thms
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Numeric.Timestamp.Thms
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Formats.W3CDateTime

open Silmaril.Formats.W3CDateTime
open Silmaril.Numeric.Gregorian (CivilDate CivilMonth MonthInterval yearStart)
open Silmaril.Numeric.Timestamp (Ticks TickUnit)

theorem year_observe {year : Field4} (digits : (Value.year year).Digits) :
    (Value.year year).observe =
      .ok (.civil ⟨yearStart year.number, yearStart ((year.number : Int) + 1)⟩) := by
  simp [Value.observe, Value.Valid, digits]

theorem year_contains (year : Field4) (day : Int) :
    (⟨yearStart year.number, yearStart ((year.number : Int) + 1)⟩ : MonthInterval).Contains day ↔
      (CivilDate.ofEpochDay day).year = year.number :=
  CivilDate.ofEpochDay_year_eq_iff.symm

theorem month_observe {fields : MonthFields} {bounds : MonthInterval}
    (digits : (Value.month fields).Digits) :
    (Value.month fields).observe = .ok (.civil bounds) ↔ fields.civil.interval? = some bounds := by
  cases h : fields.civil.interval? with
  | none => simp [Value.observe, Value.Valid, digits, h]
  | some actual =>
    have valid := (CivilMonth.interval?_isSome_iff fields.civil).mp (by simp [h])
    simp [Value.observe, Value.Valid, digits, valid, h]

theorem date_observe {fields : DateFields} {day : Int} (digits : (Value.date fields).Digits) :
    (Value.date fields).observe = .ok (.civil ⟨day, day + 1⟩) ↔
      CivilDate.ofEpochDay day = fields.civil := by
  have encoding : fields.civil.toEpochDay? = some day ↔ CivilDate.ofEpochDay day = fields.civil :=
    ⟨CivilDate.ofEpochDay_toEpochDay?, fun equal => equal ▸ CivilDate.toEpochDay?_ofEpochDay day⟩
  rw [← encoding]
  cases h : fields.civil.toEpochDay? with
  | none => simp [Value.observe, Value.Valid, digits, h]
  | some actual =>
    have valid : fields.civil.Valid := by
      by_contra invalid
      have missing := (CivilDate.toEpochDay?_eq_none_iff fields.civil).mpr invalid
      rw [h] at missing
      contradiction
    simp [Value.observe, Value.Valid, digits, valid, h, MonthInterval.mk.injEq]

theorem timed_observe {date : DateFields} {time : MinuteFields} {seconds : Seconds} {zone : Zone}
    (digits : (Value.timed date time seconds zone).Digits)
    (valid : (Value.timed date time seconds zone).Valid) {day : Int}
    (encoded : date.civil.toEpochDay? = some day) :
    (Value.timed date time seconds zone).observe = .ok (Internal.observeTimed day time seconds zone) := by
  simp only [Value.observe, digits, valid, and_self, ↓reduceIte, encoded, Option.elim_some]

theorem same_offset_observe (date : DateFields) (time : MinuteFields) (seconds : Seconds) {left right : Zone}
    (lhs : (Value.timed date time seconds left).Digits ∧ (Value.timed date time seconds left).Valid)
    (rhs : (Value.timed date time seconds right).Digits ∧ (Value.timed date time seconds right).Valid)
    (offset : left.minutes = right.minutes) :
    (Value.timed date time seconds left).observe = (Value.timed date time seconds right).observe := by
  simp [Value.observe, lhs, rhs, Internal.observeTimed, Internal.utcMinuteStart, offset]

private theorem denominator_pos (value : ExactInstant) : 0 < value.denominator :=
  Int.pow_pos (by decide)

private theorem unit_pos (unit : TickUnit) : 0 < unit.nanosecondsPerTick := by
  cases unit <;> decide

theorem ticks_cross_mul {value : ExactInstant} {unit : TickUnit} {ticks : Ticks .utcInstant unit} :
    value.toTicks unit = .ok ticks ↔
      ticks.denote.ticks * value.denominator = value.numerator * 1000000000 := by
  have divisor : value.denominator * unit.nanosecondsPerTick ≠ 0 :=
    ne_of_gt (Int.mul_pos (denominator_pos value) (unit_pos unit))
  change (if (value.numerator * 1000000000) % (value.denominator * unit.nanosecondsPerTick) = 0 then
    Except.ok ⟨value.numerator * 1000000000 / (value.denominator * unit.nanosecondsPerTick)⟩
    else Except.error ProjectionError.precisionLoss) = .ok ticks ↔
      (ticks.ticks * unit.nanosecondsPerTick) * value.denominator = value.numerator * 1000000000
  rw [mul_assoc, mul_comm unit.nanosecondsPerTick]
  constructor
  · intro h
    split at h
    next exactGrid =>
      cases h
      exact Int.ediv_mul_cancel_of_emod_eq_zero exactGrid
    next => contradiction
  · intro h
    rw [← h, Int.mul_emod_left, ite_eq_left rfl, Int.mul_ediv_cancel _ divisor]

theorem ticks_denote {value : ExactInstant} {unit : TickUnit} {ticks : Ticks .utcInstant unit} :
    value.toTicks unit = .ok ticks ↔ (ticks.denote.ticks : ℚ) = value.seconds * 1000000000 := by
  rw [ticks_cross_mul, ExactInstant.seconds, div_mul_eq_mul_div,
    eq_div_iff (show (value.denominator : ℚ) ≠ 0 by exact_mod_cast (denominator_pos value).ne')]
  exact_mod_cast (Iff.rfl :
    ticks.denote.ticks * value.denominator = value.numerator * 1000000000 ↔
      ticks.denote.ticks * value.denominator = value.numerator * 1000000000)

theorem value_ticks_denote {value : Value} {unit : TickUnit} {ticks : Ticks .utcInstant unit} :
    value.toUtcTicks unit = .ok ticks ↔
      ∃ instant, value.observe = .ok (.instant instant) ∧
        (ticks.denote.ticks : ℚ) = instant.seconds * 1000000000 := by
  unfold Value.toUtcTicks Value.toExactInstant
  cases result : value.observe with
  | error reason => simp [bind, Except.bind]
  | ok observation =>
    cases observation <;> simp [bind, Except.bind, ticks_denote]

theorem ticks_rescale {value : ExactInstant} {nanos : Ticks .utcInstant .nanosecond}
    {unit : TickUnit} {ticks : Ticks .utcInstant unit}
    (encoded : value.toTicks .nanosecond = .ok nanos) :
    value.toTicks unit = .ok ticks ↔ nanos.rescale unit = some ticks := by
  rw [ticks_denote, Ticks.rescale_eq_some_iff]
  have coordinate := ticks_denote.mp encoded
  rw [← coordinate]
  generalize nanos.denote = left
  generalize ticks.denote = right
  cases left; cases right
  simp only [Ticks.mk.injEq]
  exact_mod_cast (eq_comm : _ = _ ↔ _ = _)

theorem nanoseconds_precisionLoss (value : ExactInstant) :
    value.toTicks .nanosecond = .error .precisionLoss ↔
      ¬ value.denominator ∣ (value.coefficient : Int) * 1000000000 := by
  simp only [ExactInstant.toTicks, TickUnit.nanosecondsPerTick, Int.mul_one]
  split
  next onGrid =>
    simp only [reduceCtorEq, false_iff, not_not]
    rw [← Int.dvd_iff_emod_eq_zero, ExactInstant.numerator, Int.add_mul, Int.mul_right_comm] at onGrid
    exact (Int.dvd_add_right (Int.dvd_mul_left _ _)).mp onGrid
  next offGrid =>
    simp only [true_iff]
    rw [← Int.dvd_iff_emod_eq_zero, ExactInstant.numerator, Int.add_mul, Int.mul_right_comm] at offGrid
    exact fun h => offGrid ((Int.dvd_add_right (Int.dvd_mul_left _ _)).mpr h)

end Silmaril.Proofs.Formats.W3CDateTime
