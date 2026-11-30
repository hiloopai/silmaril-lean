module

public import Silmaril.Formats.HttpDate.Defs
import Silmaril.Numeric.Gregorian.Thms

public section

namespace Silmaril.Proofs.Formats.HttpDate

open Silmaril.Formats.HttpDate
open Silmaril.Formats.InternetDate (ClockTime weekday?)

theorem parseSyntax?_iff (input : String) (fields : Syntax) :
    parseSyntax? input = some fields ↔
      Internal.syntaxParser.run input.toList = some (fields, []) := by
  unfold parseSyntax? Formats.InternetDate.Internal.runAll?
  split
  · simp_all
  · constructor
    · simp
    · rename_i incompatible
      intro h
      exact (incompatible fields h).elim

private theorem checkResolved_sound {fields : Syntax} {year : Int} {value : UtcDateTime}
    (h : Internal.checkResolved fields year = some value) :
    value.InRange ∧ weekday? value.date = some fields.weekday := by
  simp only [Internal.checkResolved] at h
  split at h
  · cases h
    assumption
  · contradiction

theorem parse?_sound {profile : Profile} {input : String} {value : UtcDateTime}
    (h : parse? profile input = some value) :
    ∃ fields, parseSyntax? input = some fields ∧
      value.InRange ∧ weekday? value.date = some fields.weekday := by
  obtain ⟨fields, parsed, resolved⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨fields, parsed, ?_⟩
  cases profile <;> cases hform : fields.form <;>
    simp only [resolve?, hform] at resolved
  all_goals try contradiction
  all_goals try exact checkResolved_sound resolved
  split at resolved
  · exact checkResolved_sound resolved
  · contradiction

theorem render?_exists_iff (value : UtcDateTime) :
    (∃ text, render? value = some text) ↔ value.InRange := by
  by_cases valid : value.InRange
  · have day : value.date.toEpochDay? ≠ none := by
      rw [ne_eq, Numeric.Gregorian.CivilDate.toEpochDay?_eq_none_iff, not_not]
      exact valid.2.2.1
    cases h : value.date.toEpochDay? with
    | none => exact False.elim (day h)
    | some d => simp [render?, valid, weekday?, h]
  · simp [render?, valid]

theorem expandYear_spec (bound : UtcDateTime) (suffix month day : Nat) (time : ClockTime) :
    let year := expandYear bound suffix month day time
    year % 100 = (suffix : Int) % 100 ∧ year ≤ bound.date.year ∧
      (year = bound.date.year → ¬ laterInYear month day time bound) ∧
      ∀ other : Int, other % 100 = (suffix : Int) % 100 → other ≤ bound.date.year →
        (other = bound.date.year → ¬ laterInYear month day time bound) → other ≤ year := by
  dsimp only
  simp only [expandYear]
  split
  · rename_i rollover
    obtain ⟨sameYear, later⟩ := rollover
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro other suffixMatches yearBound atCutoff
    have earlier : other < bound.date.year := by
      by_contra! notEarlier
      exact atCutoff (by omega) later
    omega
  · rename_i noRollover
    refine ⟨by omega, by omega, fun same later => noRollover ⟨same, later⟩, ?_⟩
    intro other suffixMatches yearBound _
    omega

end Silmaril.Proofs.Formats.HttpDate
