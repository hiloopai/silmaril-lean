module

public import Silmaril.Formats.PackedDateTime.Defs
import Silmaril.Formats.DateInterop.Thms
import Silmaril.Formats.ISO8601.Thms
import Silmaril.Numeric.Gregorian.Thms

public section

namespace Silmaril.Proofs.Formats.PackedDateTime

open Silmaril.Formats.PackedDateTime
open Silmaril.Formats.DateInterop
open Silmaril.Formats.ISO8601 (LocalDateTime)
open Silmaril.Numeric.Gregorian (CivilDate daysInMonth_eq daysInYear yearStart yearStart_succ)

private theorem day_le_31 {date : CivilDate} (valid : date.Valid) : date.day ≤ 31 := by
  have length := valid.2.2.2
  rw [daysInMonth_eq, ite_eq_left ⟨valid.1, valid.2.1⟩] at length
  split at length <;> split at length <;> omega

namespace Compact

open Silmaril.Formats.PackedDateTime.Compact
open Silmaril.Formats.PackedDateTime.Compact.Internal
open Silmaril.Numeric.DecimalText (parseNat digitsValue)

private theorem parsePair_digits {a b : Char} (ha : a.isDigit = true) (hb : b.isDigit = true) :
    parsePair a b = some (10 * (a.toNat - 48) + (b.toNat - 48)) := by
  simp [parsePair, parseNat, digitsValue, ha, hb, Nat.ofDigitChars_cons]

private theorem parsePair_renderPair {n : Nat} (bound : n < 100) :
    parsePair (renderPair n).1 (renderPair n).2 = some n := by
  have tens : n / 10 < 10 := by omega
  have ones : n % 10 < 10 := by omega
  simp only [renderPair]
  rw [parsePair_digits (by simp [Nat.isDigit_digitChar, tens]) (by simp [Nat.isDigit_digitChar, ones]),
    Nat.toNat_digitChar_sub_48_of_lt_ten tens, Nat.toNat_digitChar_sub_48_of_lt_ten ones]
  congr 1
  omega

private theorem renderPair_parsePair {a b : Char} {n : Nat} (h : parsePair a b = some n) :
    n < 100 ∧ renderPair n = (a, b) := by
  have digits : a.isDigit = true ∧ b.isDigit = true := by
    cases ha : a.isDigit <;> cases hb : b.isDigit <;>
      simp_all [parsePair, parseNat]
  rw [parsePair_digits digits.1 digits.2] at h
  obtain rfl := Option.some.inj h.symm
  have aRange := Char.isDigit_iff_toNat.mp digits.1
  have bRange := Char.isDigit_iff_toNat.mp digits.2
  change 48 ≤ a.toNat ∧ a.toNat ≤ 57 at aRange
  change 48 ≤ b.toNat ∧ b.toNat ≤ 57 at bRange
  have tens : (10 * (a.toNat - 48) + (b.toNat - 48)) / 10 = a.toNat - 48 := by omega
  have ones : (10 * (a.toNat - 48) + (b.toNat - 48)) % 10 = b.toNat - 48 := by omega
  refine ⟨by omega, ?_⟩
  simp only [renderPair, tens, ones, Prod.mk.injEq, ← Char.toNat_inj]
  rw [Nat.toNat_digitChar_of_lt_ten (by omega : a.toNat - 48 < 10),
    Nat.toNat_digitChar_of_lt_ten (by omega : b.toNat - 48 < 10)]
  omega

private theorem render_spec {pivot : Nat} {reading : LocalDateTime} {input : String} :
    render? pivot reading = some input ↔
      (pivot ≤ 9900 ∧ (pivot : Int) ≤ reading.date.year ∧
        reading.date.year < (pivot : Int) + 100 ∧ reading.second.val = 0 ∧ reading.nanosecond.val = 0) ∧
      String.ofList (chars (reading.date.year % 100).toNat reading.date.month reading.date.day
        reading.hour.val reading.minute.val) = input := by
  unfold render?
  dsimp only
  split <;> simp_all

private theorem ofCivil_toOption_eq_some_iff {date : CivilDate} {hour minute : Nat}
    {reading : LocalDateTime} :
    (LocalDateTime.ofCivil date hour minute 0 0).toOption = some reading ↔
      reading.date = date ∧ reading.hour.val = hour ∧ reading.minute.val = minute ∧
        reading.second.val = 0 ∧ reading.nanosecond.val = 0 := by
  rw [← LocalDateTime.ofCivil_eq_ok_iff]
  cases LocalDateTime.ofCivil date hour minute 0 0 <;> simp [Except.toOption]

private theorem parse_render {pivot : Nat} {reading : LocalDateTime} {input : String}
    (h : render? pivot reading = some input) : parse? pivot input = some reading := by
  obtain ⟨⟨pivotBound, lower, upper, seconds, nanos⟩, rfl⟩ := render_spec.mp h
  have valid : reading.date.Valid := CivilDate.ofEpochDay_valid _
  have yearBound : (reading.date.year % 100).toNat < 100 := by omega
  have monthBound : reading.date.month < 100 := Nat.lt_of_le_of_lt valid.2.1 (by decide)
  have dayBound : reading.date.day < 100 := Nat.lt_of_le_of_lt (day_le_31 valid) (by decide)
  have hourBound : reading.hour.val < 100 := Nat.lt_trans reading.hour.isLt (by decide)
  have minuteBound : reading.minute.val < 100 := Nat.lt_trans reading.minute.isLt (by decide)
  have year : expandYear pivot (reading.date.year % 100).toNat = reading.date.year := by
    unfold expandYear
    omega
  simp only [parse?, pivotBound, ite_true, String.toList_ofList, chars, parseChars?,
    parsePair_renderPair yearBound, parsePair_renderPair monthBound, parsePair_renderPair dayBound,
    parsePair_renderPair hourBound, parsePair_renderPair minuteBound]
  exact ofCivil_toOption_eq_some_iff.mpr ⟨by rw [year], rfl, rfl, seconds, nanos⟩

private theorem render_parse {pivot : Nat} {input : String} {reading : LocalDateTime}
    (h : parse? pivot input = some reading) : render? pivot reading = some input := by
  unfold parse? at h
  split at h
  next pivotBound =>
    unfold parseChars? at h
    split at h
    next y₁ y₂ m₁ m₂ d₁ d₂ h₁ h₂ i₁ i₂ spelling =>
      simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨yy, py, month, pm, day, pd, hour, ph, minute, pi, read⟩ := h
      obtain ⟨yyBound, ry⟩ := renderPair_parsePair py
      obtain ⟨_, rm⟩ := renderPair_parsePair pm
      obtain ⟨_, rd⟩ := renderPair_parsePair pd
      obtain ⟨_, rh⟩ := renderPair_parsePair ph
      obtain ⟨_, ri⟩ := renderPair_parsePair pi
      obtain ⟨date, hours, minutes, seconds, nanos⟩ := ofCivil_toOption_eq_some_iff.mp read
      refine render_spec.mpr ⟨⟨pivotBound, ?_, ?_, seconds, nanos⟩, ?_⟩
      · rw [date]
        dsimp only [expandYear]
        omega
      · rw [date]
        dsimp only [expandYear]
        omega
      · have year : (expandYear pivot yy % 100).toNat = yy := by
          unfold expandYear
          omega
        apply String.toList_injective
        rw [String.toList_ofList, spelling, date, hours, minutes]
        dsimp only
        rw [year]
        simp [chars, ry, rm, rd, rh, ri]
    next => contradiction
  next => contradiction

theorem parse_eq_some_iff {pivot : Nat} {input : String} {reading : LocalDateTime} :
    parse? pivot input = some reading ↔ render? pivot reading = some input :=
  ⟨render_parse, parse_render⟩

end Compact

namespace Packed

open Silmaril.Formats.PackedDateTime.Packed
open Silmaril.Formats.PackedDateTime.Packed.Internal

private theorem ofCivil_spec {date : CivilDate} {code : Int} :
    ofCivil? date = some code ↔
      (-9999 ≤ date.year ∧ date.year ≤ 9999 ∧ date.Valid) ∧ codeOf date = code := by
  unfold ofCivil?
  split <;> simp_all

private theorem toCivil_spec {code : Int} {date : CivilDate} :
    toCivil? code = some date ↔
      (magnitude code < 100000000 ∧ ¬ (code < 0 ∧ (fields code).year = 0) ∧
        (fields code).Valid) ∧ fields code = date := by
  unfold toCivil?
  dsimp only
  split <;> simp_all

private theorem fields_codeOf {date : CivilDate} (valid : date.Valid) :
    fields (codeOf date) = date := by
  have monthPos := valid.1
  have monthBound := valid.2.1
  have dayPos := valid.2.2.1
  have dayBound := day_le_31 valid
  rcases date with ⟨year, month, day⟩
  dsimp only at monthPos monthBound dayPos dayBound
  apply CivilDate.ext <;>
    simp only [fields, magnitude, codeOf] <;> split <;> omega

private theorem codeOf_fields {code : Int} (canonical : ¬ (code < 0 ∧ (fields code).year = 0)) :
    codeOf (fields code) = code := by
  have recombine (value : Int) :
      value / 10000 * 10000 + ((value / 100 % 100).toNat : Int) * 100 +
        (value % 100).toNat = value := by
    have h := Int.ediv_ediv_of_nonneg (x := value) (z := 100) (by decide : (0 : Int) ≤ 100)
    change value / 100 / 100 = value / 10000 at h
    have month := Int.mul_ediv_add_emod (value / 100) 100
    have day := Int.mul_ediv_add_emod value 100
    omega
  by_cases negative : code < 0
  · simp only [fields, codeOf, magnitude, negative, ite_true, true_and] at canonical ⊢
    have recovered := recombine (-code)
    split <;> omega
  · simp only [fields, codeOf, magnitude, negative, ite_false]
    have recovered := recombine code
    split <;> omega

theorem toCivil_eq_some_iff {code : Int} {date : CivilDate} :
    toCivil? code = some date ↔ ofCivil? date = some code := by
  rw [toCivil_spec, ofCivil_spec]
  constructor
  · rintro ⟨⟨width, canonical, valid⟩, rfl⟩
    refine ⟨⟨?_, ?_, valid⟩, codeOf_fields canonical⟩
    all_goals simp only [fields, magnitude] at width ⊢; split <;> omega
  · rintro ⟨⟨lower, upper, valid⟩, rfl⟩
    have monthPos := valid.1
    have monthBound := valid.2.1
    have dayPos := valid.2.2.1
    have dayBound := day_le_31 valid
    have decoded := fields_codeOf valid
    refine ⟨⟨?_, ?_, decoded.symm ▸ valid⟩, decoded⟩
    · dsimp only [magnitude, codeOf]
      split <;> split <;> omega
    · rw [decoded]
      dsimp only [codeOf]
      split <;> omega

theorem code_bounds {code : Int} {date : CivilDate} (h : toCivil? code = some date) :
    -99991231 ≤ code ∧ code ≤ 99991231 := by
  obtain ⟨⟨lower, upper, valid⟩, rfl⟩ := ofCivil_spec.mp (toCivil_eq_some_iff.mp h)
  have monthBound := valid.2.1
  have dayBound := day_le_31 valid
  dsimp only [codeOf]
  split <;> omega

theorem ofParquetDate_isSome_iff (value : ParquetDate.Payload) :
    (ofParquetDate? value).isSome = true ↔
      -9999 ≤ (ParquetDate.toCivil value).year ∧ (ParquetDate.toCivil value).year ≤ 9999 := by
  have valid : (ParquetDate.toCivil value).Valid := CivilDate.ofEpochDay_valid _
  simp [ofParquetDate?, ofCivil?, valid]

private theorem yearStart_mono : Monotone yearStart := by
  apply monotone_int_of_le_succ
  intro year
  rw [yearStart_succ]
  omega

theorem toParquetDate_eq_some_iff {code : Int} {value : ParquetDate.Payload} :
    toParquetDate? code = some value ↔ ofParquetDate? value = some code := by
  simp only [toParquetDate?, ofParquetDate?, Option.bind_eq_some_iff,
    ParquetDate.ofCivil?_eq_some_iff, toCivil_eq_some_iff]
  exact ⟨fun ⟨_, packed, rfl⟩ => packed, fun packed => ⟨_, packed, rfl⟩⟩

theorem toParquetDate_isSome_iff (code : Int) :
    (toParquetDate? code).isSome = (toCivil? code).isSome := by
  cases h : toCivil? code with
  | none => simp [toParquetDate?, h]
  | some date =>
    obtain ⟨⟨lower, upper, valid⟩, _⟩ := ofCivil_spec.mp (toCivil_eq_some_iff.mp h)
    cases encoded : date.toEpochDay? with
    | none => exact False.elim (CivilDate.toEpochDay?_eq_none_iff date |>.mp encoded <| valid)
    | some day =>
      have year := (CivilDate.ofEpochDay_year_eq_iff (day := day) (year := date.year)).mp
        (congrArg CivilDate.year (CivilDate.ofEpochDay_toEpochDay? encoded))
      have first := yearStart_mono lower
      have last := yearStart_mono (show date.year + 1 ≤ 10000 by omega)
      have minDay : yearStart (-9999) = -4371587 := by decide
      have maxDay : yearStart 10000 = 2932897 := by decide
      have fits : -2147483648 ≤ day ∧ day ≤ 2147483647 := by omega
      simpa [toParquetDate?, h, Silmaril.Formats.DateInterop.Date32.ofCivil?, encoded] using
        (ParquetDate.ofEpochDay?_isSome_iff day).mpr fits

end Packed

end Silmaril.Proofs.Formats.PackedDateTime
