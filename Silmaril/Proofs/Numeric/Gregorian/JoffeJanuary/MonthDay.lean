module

public import Silmaril.Numeric.Gregorian.JoffeJanuary.Defs
import Silmaril.Numeric.Gregorian.AlgorithmBridge.Thms
import Silmaril.Numeric.Gregorian.ISODate.Thms
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

public section

namespace Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.JoffeJanuary
open Silmaril.Numeric.Gregorian.JoffeJanuary.Internal

private def monthLength (leap : Bool) (month : Nat) : Nat :=
  if month = 2 then (if leap then 29 else 28)
  else if month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 then 30 else 31

private def matchesMonth (leap : Bool) (ordinal : Nat) (fields : Nat × Nat) : Prop :=
  1 ≤ fields.1 ∧ fields.1 ≤ 12 ∧ 1 ≤ fields.2 ∧ fields.2 ≤ monthLength leap fields.1 ∧
    Silmaril.Numeric.Gregorian.Internal.monthStart leap (fields.1 - 1) + fields.2 = (ordinal : Int)

private instance (leap : Bool) (ordinal : Nat) (fields : Nat × Nat) :
    Decidable (matchesMonth leap ordinal fields) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

private def monthCertificate (scale : MonthScale) (leap : Bool) (ordinal : Nat) : Prop :=
  numerator scale (ordinal ≤ februaryEnd leap) ordinal leap < 4294967296 ∧
  matchesMonth leap ordinal (monthDayWord scale ordinal leap) ∧
  monthDayWord scale ordinal leap = prattMonthDay ordinal leap

private instance (scale : MonthScale) (leap : Bool) (ordinal : Nat) :
    Decidable (monthCertificate scale leap ordinal) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

-- All valid ordinals in each of the two Gregorian month patterns.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem month_cycle (scale : MonthScale) (leap : Bool) :
    ∀ i : Fin (if leap then 366 else 365), monthCertificate scale leap (i.val + 1) := by
  cases scale <;> cases leap <;> decide

private theorem certificate (scale : MonthScale) (date : OrdinalDate) (valid : date.Valid) :
    monthCertificate scale (isLeapYear date.year) date.ordinal := by
  obtain ⟨lo, hi⟩ := valid
  change date.ordinal ≤ (if isLeapYear date.year then 366 else 365) at hi
  simpa only [Nat.sub_add_cancel lo] using
    month_cycle scale (isLeapYear date.year) ⟨date.ordinal - 1, by omega⟩

theorem ordinalToCivil_eq (scale : MonthScale) (date : OrdinalDate) (valid : date.Valid) :
    date.toCivil? = some (ordinalToCivil scale date (isLeapYear date.year)) := by
  let fields := monthDayWord scale date.ordinal (isLeapYear date.year)
  obtain ⟨lo, hi, first, last, offset⟩ := (certificate scale date valid).2.1
  change 1 ≤ fields.1 at lo
  change fields.1 ≤ 12 at hi
  have civilValid : (⟨date.year, fields.1, fields.2⟩ : CivilDate).Valid := by
    refine ⟨lo, hi, first, ?_⟩
    simpa [daysInMonth_eq, lo, hi, monthLength] using last
  have enc : (⟨date.year, fields.1, fields.2⟩ : CivilDate).toEpochDay? =
      some (yearStart date.year + date.ordinal - 1) := by
    rw [CivilDate.toEpochDay?, ite_eq_left civilValid]
    congr 1
    dsimp only
    change Silmaril.Numeric.Gregorian.Internal.monthStart (isLeapYear date.year) (fields.1 - 1) +
      (fields.2 : Int) = (date.ordinal : Int) at offset
    omega
  simp [OrdinalDate.toCivil?, OrdinalDate.toEpochDay?, valid,
    CivilDate.ofEpochDay_toEpochDay? enc, ordinalToCivil, fields]

theorem ordinalNumerator_fits (scale : MonthScale) (date : OrdinalDate) (valid : date.Valid) :
    let leap := isLeapYear date.year
    numerator scale (date.ordinal ≤ februaryEnd leap) date.ordinal leap < 4294967296 :=
  (certificate scale date valid).1

theorem pratt_agrees (scale : MonthScale) (date : OrdinalDate) (valid : date.Valid) :
    prattOrdinalToCivil date (isLeapYear date.year) =
      ordinalToCivil scale date (isLeapYear date.year) := by
  simp only [prattOrdinalToCivil, ordinalToCivil, (certificate scale date valid).2.2]

theorem printed_cutoff_invalid (scale : MonthScale) (year : Int) :
    let leap := isLeapYear year
    let date : OrdinalDate := ⟨year, februaryEnd leap⟩
    date.Valid ∧ printedOrdinalToCivil scale date leap = ⟨year, 2, 30⟩ ∧
      ¬ (printedOrdinalToCivil scale date leap).Valid := by
  dsimp only
  have fields (leap : Bool) :
      monthDay scale (numerator scale false (februaryEnd leap) leap) = (2, 30) := by
    cases scale <;> cases leap <;> decide
  have out : printedOrdinalToCivil scale ⟨year, februaryEnd (isLeapYear year)⟩
      (isLeapYear year) = ⟨year, 2, 30⟩ := by
    simp [printedOrdinalToCivil, fields]
  rw [out]
  simp only [OrdinalDate.Valid, daysInYear, CivilDate.Valid, daysInMonth_eq]
  cases isLeapYear year <;> decide

end Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary
