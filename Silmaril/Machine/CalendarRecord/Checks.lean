module

import Silmaril.Machine.CalendarRecord.Thms
import Silmaril.Machine.CalendarRecord.HKO2025
import Silmaril.Numeric.Gregorian.ISODate.Defs
-- Expose the standard calendar computations to kernel reduction in these checks.
import all Std.Time.Date.Unit.Month
import all Std.Time.Date.Unit.Year

namespace Silmaril.Machine.CalendarRecord

open Silmaril.Logic.Fragments
open Silmaril.Numeric (DayIndex)
open Silmaril.Numeric.Gregorian (CivilDate WeekDate)
open HKO2025

private def recordAt? (day : Option DayIndex) : Option (Option (List Month)) :=
  (day.bind profile.day?).map fun d => model source ⟨d, Set.mem_univ d⟩

example : (⟨2025, 6, 25⟩ : CivilDate).toEpochDay? = some june25 ∧
    (⟨2025, 7, 25⟩ : CivilDate).toEpochDay? = some july25 ∧
    (⟨2025, 8, 23⟩ : CivilDate).toEpochDay? = some august23 := by decide

example : recordAt? (⟨2025, 6, 25⟩ : CivilDate).toEpochDay? = some (some [.ordinary 6]) ∧
    recordAt? (⟨2025, 7, 25⟩ : CivilDate).toEpochDay? = some (some [.intercalary 6]) ∧
    recordAt? (⟨2025, 8, 23⟩ : CivilDate).toEpochDay? = some (some [.ordinary 7]) := by decide

example : recordAt? (⟨2025, 26, 3⟩ : WeekDate).toEpochDay? = some (some [.ordinary 6]) ∧
    recordAt? (⟨2025, 30, 5⟩ : WeekDate).toEpochDay? = some (some [.intercalary 6]) ∧
    recordAt? (⟨2025, 34, 6⟩ : WeekDate).toEpochDay? = some (some [.ordinary 7]) := by decide

-- An in-window omission, an out-of-window label, and an invalid Gregorian input.
example : recordAt? (⟨2025, 8, 22⟩ : CivilDate).toEpochDay? = some none ∧
    recordAt? (⟨2025, 8, 24⟩ : CivilDate).toEpochDay? = none ∧
    recordAt? (⟨2025, 6, 31⟩ : CivilDate).toEpochDay? = none := by decide

private def july : Signature profile := {d | d.val = july25}
private def julyDay : july.Observation := ⟨⟨july25, by decide⟩, rfl⟩
private theorem julyIncluded : july ⊆ (Set.univ : Signature profile) :=
  fun _ _ => Set.mem_univ _

private def repeated : Claim july Month := ⟨julyDay, .assignment (.intercalary 6)⟩
private def ordinary : Claim july Month := ⟨julyDay, .assignment (.ordinary 6)⟩

private def julyStatement : Sentence july Month :=
  .conj (.atom ⟨repeated, source⟩) (.neg (.atom ⟨ordinary, source⟩))

example : julyStatement.Holds (model.reduct julyIncluded) := by
  apply (Sentence.holds_translate_iff julyIncluded model julyStatement).1
  change model.Holds ((⟨repeated, source⟩ : Atom july Month).translate julyIncluded) ∧
    ¬ model.Holds ((⟨ordinary, source⟩ : Atom july Month).translate julyIncluded)
  decide

-- A different, unsupplied version cannot be recovered from the anonymous claim.
private def unsupplied : Source := { source with version := "unsupplied" }

example : (model.reduct julyIncluded).forgetSource repeated ∧
    ¬ (model.reduct julyIncluded).Holds ⟨repeated, unsupplied⟩ := by
  have h : (model.reduct julyIncluded).Holds ⟨repeated, source⟩ := by decide
  exact ⟨Model.forgetSource_positive _ (.atom ⟨repeated, source⟩) h, by decide⟩

-- These are synthetic states of the adapter, independent of the HKO publication.
example : (Finding.noAssignment : Finding Month).RecordedBy (some []) ∧
    ¬ (Finding.noAssignment : Finding Month).RecordedBy none ∧
    ¬ (Finding.assignment (Month.ordinary 6)).RecordedBy none := by decide

example :
    (Finding.assignment (Month.ordinary 6)).RecordedBy (some [.ordinary 6, .intercalary 6]) ∧
    (Finding.assignment (Month.intercalary 6)).RecordedBy (some [.ordinary 6, .intercalary 6]) :=
  by decide

end Silmaril.Machine.CalendarRecord
