module

public import Silmaril.Formats.PosixStrftime.Defs
public import Silmaril.Formats.ISO8601.UTCText.Thms
import Silmaril.Numeric.Gregorian.Thms

public section

namespace Silmaril.Proofs.Formats.PosixStrftime

open Silmaril.Formats.PosixStrftime
open Silmaril.Formats.PosixStrftime.Internal
open Silmaril.Formats
open Silmaril.Numeric.Gregorian (CivilDate)
open Silmaril.Numeric.Timestamp (Ticks)
open Silmaril.Numeric.UnixRepresentation (CivilTime)

private theorem code_ofCode {code : Char} {directive : Directive}
    (read : Directive.ofCode? code = some directive) : directive.code = code := by
  unfold Directive.ofCode? at read
  split at read <;> cases read <;> rfl

private theorem scan_ordinary (char : Char) (rest : List Char)
    (notPercent : char ≠ '%') (notNul : char ≠ '\x00') :
    scan (char :: rest) = (scan rest).map (Token.ordinary char notPercent notNul :: ·) := by
  rw [scan.eq_def]
  simp [notPercent, notNul]

private theorem scan_spelling (tokens : List Token) :
    scan (tokens.flatMap Token.spelling) = .ok tokens := by
  induction tokens with
  | nil => rfl
  | cons token tokens ih =>
    cases token with
    | ordinary char notPercent notNul =>
      simp [Token.spelling, scan_ordinary char _ notPercent notNul, ih, Except.map]
    | conversion directive =>
      cases directive <;>
        simp [Token.spelling, scan, Directive.code, Directive.ofCode?, ih, Except.map]

private theorem spelling_scan (chars : List Char) (tokens : List Token)
    (read : scan chars = .ok tokens) : tokens.flatMap Token.spelling = chars := by
  cases chars with
  | nil =>
    have empty : [] = tokens := Except.ok.inj read
    rw [← empty, List.flatMap_nil]
  | cons char rest =>
    by_cases percent : char = '%'
    · subst char
      cases rest with
      | nil => simp [scan] at read
      | cons code tail =>
        by_cases nul : code = '\x00'
        · simp [scan, nul] at read
        cases found : Directive.ofCode? code with
        | none => simp [scan, nul, found] at read
        | some directive =>
          cases decoded : scan tail with
          | error error => simp [scan, nul, found, decoded, Except.map] at read
          | ok next =>
            have matchTokens : Token.conversion directive :: next = tokens := by
              simpa [scan, nul, found, decoded, Except.map] using read
            rw [← matchTokens]
            simp [Token.spelling, code_ofCode found, spelling_scan tail next decoded]
    · by_cases nul : char = '\x00'
      · subst char
        rw [scan.eq_def] at read
        simp at read
      rw [scan_ordinary char rest percent nul] at read
      cases decoded : scan rest with
      | error error => simp [decoded, Except.map] at read
      | ok next =>
        have matchTokens : Token.ordinary char percent nul :: next = tokens := by
          simpa [decoded, Except.map] using read
        rw [← matchTokens]
        simp [Token.spelling, spelling_scan rest next decoded]
termination_by chars.length

theorem compile_eq_ok_iff (pattern : String) (tokens : List Token) :
    compile pattern = .ok tokens ↔ spell tokens = pattern := by
  constructor
  · intro read
    rw [spell, spelling_scan pattern.toList tokens read, String.ofList_toList]
  · rintro rfl
    simpa [compile, spell] using scan_spelling tokens

theorem format_date_eq (context : Context) (time : BrokenDown) :
    format context time "%F" = format context time "%Y-%m-%d" := by
  change render context time [.conversion .date] =
    render context time [.conversion .year, .ordinary '-' (by decide) (by decide), .conversion .month,
      .ordinary '-' (by decide) (by decide), .conversion .day]
  simp only [render, List.flatMap_cons, List.flatMap_nil, tokenChars, directiveChars, dateChars,
    List.append_nil, List.cons_append, List.append_assoc]

theorem format_utc (context : Context) (value : Ticks .utcInstant .second)
    (year : 1000 ≤ (CivilTime.ofTicks value).date.year ∧
      (CivilTime.ofTicks value).date.year < 10000) :
    let civil := CivilTime.ofTicks value
    let reading : BrokenDown := ⟨civil.date, civil.hour, civil.minute, civil.second⟩
    ∃ text, format context reading "%FT%TZ" = .ok text ∧ ISO8601.UTCText.format value = .ok text := by
  dsimp only
  let civil := CivilTime.ofTicks value
  let reading : BrokenDown := ⟨civil.date, civil.hour, civil.minute, civil.second⟩
  change ∃ text, format context reading "%FT%TZ" = .ok text ∧ ISO8601.UTCText.format value = .ok text
  have validDate : reading.date.Valid := CivilDate.ofEpochDay_valid _
  have validClock : reading.ClockValid := by
    dsimp [reading, BrokenDown.ClockValid, civil, CivilTime.ofTicks, CivilTime.ofTimespec]
    omega
  have covered : reading.YearCovered := year
  have isoYear : 0 ≤ civil.date.year ∧ civil.date.year < 10000 :=
    ⟨Int.le_trans (by decide : (0 : Int) ≤ 1000) year.1, year.2⟩
  refine ⟨String.ofList (dateChars civil.date ++ ['T'] ++ timeChars reading ++ ['Z']), ?_, ?_⟩
  · change render context reading [.conversion .date, .ordinary 'T' (by decide) (by decide),
      .conversion .time, .ordinary 'Z' (by decide) (by decide)] = _
    simp only [render, validDate, validClock, covered, not_true_eq_false, ite_false,
      List.flatMap_cons, List.flatMap_nil, tokenChars, directiveChars, List.append_nil,
      List.cons_append, List.append_assoc]
    rfl
  · unfold ISO8601.UTCText.format
    rw [ite_eq_left isoYear]
    simp only [ISO8601.UTCText.Internal.civilChars, ISO8601.UTCText.Internal.suffix,
      ISO8601.UTCText.fractionWidth, ite_true, ISO8601.UTCText.Internal.paddedDigits,
      reading, dateChars, yearChars, timeChars, paddedDigits, List.append_assoc]
    rfl

end Silmaril.Proofs.Formats.PosixStrftime
