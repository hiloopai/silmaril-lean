module

public import Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Defs
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2.Inverse

/-! The witnesses immediately outside all six exact decoder ranges. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.BenjoffeFast32V2

private theorem valid_smallDay (date : CivilDate)
    (month : 1 ≤ date.month ∧ date.month ≤ 12) (day : 1 ≤ date.day ∧ date.day ≤ 28) :
    date.Valid := by
  refine ⟨month.1, month.2, day.1, ?_⟩
  rw [daysInMonth_eq, ite_eq_left month]
  split <;> split <;> omega

theorem lower_failure (p : Profile) (width : CompareWidth) :
    (decodeCpp p width (p.lower - 1)).toEpochDay? = some (p.lower - 2) := by
  rw [encode_exact (valid_smallDay _ (by cases p <;> cases width <;> decide +kernel)
    (by cases p <;> cases width <;> decide +kernel))]
  cases p <;> cases width <;> decide +kernel

theorem upper_failure (p : Profile) (width : CompareWidth) :
    (decodeCpp p width (p.upper + 1)).toEpochDay? = some (p.upper + 2) := by
  rw [encode_exact (valid_smallDay _ (by cases p <;> cases width <;> decide +kernel)
    (by cases p <;> cases width <;> decide +kernel))]
  cases p <;> cases width <;> decide +kernel

theorem maximal_interval (p : Profile) (width : CompareWidth) {lo hi : Int}
    (zero : lo ≤ 0 ∧ 0 ≤ hi)
    (exactOn : ∀ day, lo ≤ day → day ≤ hi → decodeCpp p width day = CivilDate.ofEpochDay day) :
    p.lower ≤ lo ∧ hi ≤ p.upper := by
  have bounds : p.lower ≤ 0 ∧ 0 ≤ p.upper := by cases p <;> decide
  constructor
  · by_cases h : p.lower ≤ lo
    · exact h
    have eq := exactOn (p.lower - 1) (by omega) (by omega)
    have bad := lower_failure p width
    rw [eq, CivilDate.toEpochDay?_ofEpochDay] at bad
    have := Option.some.inj bad
    omega
  · by_cases h : hi ≤ p.upper
    · exact h
    have eq := exactOn (p.upper + 1) (by omega) (by omega)
    have bad := upper_failure p width
    rw [eq, CivilDate.toEpochDay?_ofEpochDay] at bad
    have := Option.some.inj bad
    omega

end Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2
