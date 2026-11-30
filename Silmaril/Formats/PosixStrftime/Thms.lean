module

public import Silmaril.Formats.PosixStrftime.Defs
public import Silmaril.Formats.ISO8601.UTCText.Thms
import Silmaril.Proofs.Formats.PosixStrftime.Correctness

public section

namespace Silmaril.Formats.PosixStrftime

open Numeric.Timestamp (Ticks)
open Numeric.UnixRepresentation (CivilTime)

/-- Compilation recognizes exactly the spellings of the token grammar. -/
theorem compile_eq_ok_iff (pattern : String) (tokens : List Token) :
    compile pattern = .ok tokens ↔ spell tokens = pattern :=
  Proofs.Formats.PosixStrftime.compile_eq_ok_iff pattern tokens

/-- A bare `%F` has the same result as `%Y-%m-%d` throughout the profile. -/
theorem format_date_eq (context : Context) (time : BrokenDown) :
    format context time "%F" = format context time "%Y-%m-%d" :=
  Proofs.Formats.PosixStrftime.format_date_eq context time

/-- On covered years the UTC pattern agrees with the existing whole-second UTC
    codec. The input has already been split into UTC fields and the `Z` is literal. -/
theorem format_utc (context : Context) (value : Ticks .utcInstant .second)
    (year : 1000 ≤ (CivilTime.ofTicks value).date.year ∧
      (CivilTime.ofTicks value).date.year < 10000) :
    let civil := CivilTime.ofTicks value
    let reading : BrokenDown := ⟨civil.date, civil.hour, civil.minute, civil.second⟩
    ∃ text, format context reading "%FT%TZ" = .ok text ∧ ISO8601.UTCText.format value = .ok text :=
  Proofs.Formats.PosixStrftime.format_utc context value year

/-- A compiled pattern produces text exactly on the profile's input domain. -/
theorem render_succeeds_iff (context : Context) (time : BrokenDown) (tokens : List Token) :
    (∃ text, render context time tokens = .ok text) ↔
      time.date.Valid ∧ time.ClockValid ∧ time.YearCovered := by
  by_cases date : time.date.Valid <;> by_cases clock : time.ClockValid <;>
    by_cases year : time.YearCovered <;> simp [render, date, clock, year]

end Silmaril.Formats.PosixStrftime
