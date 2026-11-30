module

public import Silmaril.Formats.IonTimestamp.Defs
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Formats.IonTimestamp.Parsing

public section

namespace Silmaril.Proofs.Formats.IonTimestamp

open Silmaril.Formats.IonTimestamp
open Silmaril.Formats.IonTimestamp.Internal (placeClock)
open Silmaril.Numeric.Gregorian (CivilDate)

theorem fraction_valid_iff (f : Fraction) :
    f.Valid ↔ 0 < f.scale ∧ f.coefficient < 10 ^ f.scale := by
  by_cases h : f.coefficient = 0
  · simp [Fraction.Valid, h, Nat.pow_pos]
  · rw [Fraction.Valid]
    have hlog := Nat.log_lt_iff_lt_pow (by decide : 1 < 10) (x := f.scale) h
    exact ⟨fun hs => ⟨by omega, hlog.mp hs⟩, fun hs => hlog.mpr hs.2⟩

private theorem clock_day {fields : Fields} (h : fields.detail.time?.isSome) (minute : Int) :
    (placeClock fields minute).date = CivilDate.ofEpochDay (minute / 1440) := by
  obtain ⟨year, detail⟩ := fields
  cases detail <;> simp_all [placeClock, Fields.date, Detail.time?]

private theorem clock_time {fields : Fields} (h : fields.detail.time?.isSome) (minute : Int) :
    ((placeClock fields minute).minuteOfDay : Int) = minute % 1440 := by
  have hWithin := Int.emod_nonneg minute (by decide : (1440 : Int) ≠ 0)
  obtain ⟨year, detail⟩ := fields
  cases detail <;> simp_all [placeClock, Fields.minuteOfDay, Detail.time?, max_eq_left hWithin] <;> omega

private theorem clock_epochMinute {fields : Fields} (h : fields.detail.time?.isSome) (minute : Int) :
    (placeClock fields minute).epochMinute? = some minute := by
  rw [Fields.epochMinute?, clock_day h, CivilDate.toEpochDay?_ofEpochDay]
  simp only [Option.map_some, clock_time h]
  congr 1
  omega

theorem shift_epochMinute {fields shifted : Fields} {delta : Int}
    (h : fields.shiftMinutes? delta = some shifted) :
    shifted.epochMinute? = fields.epochMinute?.map
      (fun minute => minute + if fields.detail.time?.isSome then delta else 0) := by
  unfold Fields.shiftMinutes? at h
  split at h
  next timed =>
    obtain ⟨minute, before, after⟩ := Option.map_eq_some_iff.mp h
    rw [← after, clock_epochMinute timed, before]
    simp [timed]
  next timed =>
    cases Option.some.inj h
    simp [timed]

theorem shift_metadata {fields shifted : Fields} {delta : Int}
    (h : fields.shiftMinutes? delta = some shifted) :
    shifted.detail.offset = fields.detail.offset ∧
      shifted.detail.secondOfMinute = fields.detail.secondOfMinute ∧
      shifted.detail.fraction? = fields.detail.fraction? ∧
      shifted.detail.precision = fields.detail.precision := by
  unfold Fields.shiftMinutes? at h
  split at h
  next timed =>
    obtain ⟨minute, _, after⟩ := Option.map_eq_some_iff.mp h
    subst shifted
    obtain ⟨year, detail⟩ := fields
    cases detail <;> simp_all [placeClock, Detail.time?, Detail.offset, Detail.secondOfMinute,
      Detail.fraction?, Detail.precision]
  next =>
    cases Option.some.inj h
    simp

theorem normalize_preserves {localFields : Fields} {stamp : Timestamp}
    (h : stamp.FromLocal localFields) :
    stamp.utc.epochMinute? =
      localFields.epochMinute?.map (· - localFields.detail.offset.shift) ∧
    stamp.utc.detail.offset = localFields.detail.offset ∧
    stamp.utc.detail.secondOfMinute = localFields.detail.secondOfMinute ∧
    stamp.utc.detail.fraction? = localFields.detail.fraction? ∧
    stamp.utc.detail.precision = localFields.detail.precision := by
  obtain ⟨offset, seconds, fraction, precision⟩ := shift_metadata h.2
  refine ⟨?_, offset, seconds, fraction, precision⟩
  rw [shift_epochMinute h.2]
  cases localFields.detail <;>
    simp [Detail.time?, Detail.offset, Offset.shift, Int.sub_eq_add_neg]

theorem instant_exists (stamp : Timestamp) : ∃ instant, stamp.instant? = some instant := by
  have hDate : stamp.utc.date.toEpochDay? ≠ none := by
    simpa [CivilDate.toEpochDay?_eq_none_iff] using stamp.valid.2.2.1
  obtain ⟨day, hDay⟩ := Option.ne_none_iff_exists'.mp hDate
  simp [Timestamp.instant?, Fields.epochMinute?, hDay]

private theorem nanos_div_iff (coefficient divisor nanos : Nat) (hDivisor : 0 < divisor) :
    (if coefficient % divisor = 0 then some (coefficient / divisor) else none) = some nanos ↔
      nanos * divisor = coefficient := by
  constructor
  · split
    next h =>
      intro hNanos
      have hEq := Nat.div_add_mod coefficient divisor
      rw [h, Nat.add_zero, Option.some.inj hNanos, Nat.mul_comm] at hEq
      exact hEq
    next => simp
  · rintro rfl
    simp [Nat.mul_div_cancel _ hDivisor]

/-- Exact decimal rescaling characterized by integer cross multiplication. -/
theorem nanoseconds_iff {f : Fraction} {nanos : Nat} :
    f.nanoseconds? = some nanos ↔ nanos * 10 ^ f.scale = f.coefficient * 10 ^ 9 := by
  have pos (e : Nat) : 0 < 10 ^ e := Nat.pow_pos (by decide)
  by_cases hSmall : f.scale ≤ 9
  · have hPow : (10 : Nat) ^ 9 = 10 ^ (9 - f.scale) * 10 ^ f.scale := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hSmall]
    rw [hPow, ← Nat.mul_assoc, Nat.mul_right_cancel_iff (pos f.scale)]
    by_cases hZero : f.coefficient = 0 <;>
      simp [Fraction.nanoseconds?, hZero, hSmall, eq_comm]
  · have hPow : (10 : Nat) ^ f.scale = 10 ^ (f.scale - 9) * 10 ^ 9 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [hPow, ← Nat.mul_assoc]
    rw [Nat.mul_right_cancel_iff (pos 9)]
    by_cases hZero : f.coefficient = 0
    · have hOut : f.nanoseconds? = some 0 := by simp [Fraction.nanoseconds?, hZero]
      rw [hOut, hZero, ← Nat.zero_mul (10 ^ (f.scale - 9)),
        Nat.mul_right_cancel_iff (pos (f.scale - 9))]
      simp [eq_comm]
    · by_cases tooSmall : Nat.log 10 f.coefficient < f.scale - 9
      · have hLt : f.coefficient < 10 ^ (f.scale - 9) :=
          Nat.lt_pow_of_log_lt (by decide) tooSmall
        have hNe : nanos * 10 ^ (f.scale - 9) ≠ f.coefficient := by
          intro h
          have hNanos : 0 < nanos :=
            Nat.pos_of_ne_zero fun hz => hZero (by simpa [hz] using h.symm)
          have hGe : 10 ^ (f.scale - 9) ≤ nanos * 10 ^ (f.scale - 9) := by
            simpa using Nat.mul_le_mul_right (10 ^ (f.scale - 9)) hNanos
          omega
        simp [Fraction.nanoseconds?, hZero, hSmall, tooSmall, hNe]
      · simpa [Fraction.nanoseconds?, hZero, hSmall, tooSmall] using
          nanos_div_iff f.coefficient (10 ^ (f.scale - 9)) nanos (pos _)

theorem unix_iff {stamp : Timestamp} {projection : UnixProjection} :
    stamp.toUnix? = some projection ↔ projection.source = stamp ∧
      ∃ instant nanos, stamp.instant? = some instant ∧
        nanos * 10 ^ instant.fraction.scale = instant.fraction.coefficient * 10 ^ 9 ∧
        projection.time.ticks = instant.seconds * 1000000000 + nanos := by
  simp only [Timestamp.toUnix?, Option.bind_eq_some_iff, Option.map_eq_some_iff, nanoseconds_iff]
  constructor
  · rintro ⟨instant, hInstant, nanos, hNanos, rfl⟩
    exact ⟨rfl, instant, nanos, hInstant, hNanos, rfl⟩
  · obtain ⟨source, ⟨ticks⟩⟩ := projection
    rintro ⟨rfl, instant, nanos, hInstant, hNanos, hTicks⟩
    exact ⟨instant, hInstant, nanos, hNanos, by simp_all⟩

end Silmaril.Proofs.Formats.IonTimestamp
