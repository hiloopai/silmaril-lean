module

import Silmaril.Numeric.HistoricalLeapYear.Thms
import Silmaril.Numeric.Gregorian.Thms
-- Expose the standard calendar definitions to kernel reduction in the fixtures.
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

namespace Silmaril.Numeric.HistoricalLeapYear.Tests

open Excel

-- Excel 1900 serial 0 is outside the profile. The fictitious label at 60
-- has no chronology, and no Gregorian date can encode as serial 60.
private theorem excel1900_negative : Date1900.toLabel? (-1) = none := by decide +kernel
private theorem excel1900_zero : Date1900.toLabel? 0 = none ∧ Date1900.toEpochDay? 0 = none := by
  decide +kernel
private theorem excel1900_first_date : Date1900.toCivil? 1 = some ⟨1900, 1, 1⟩ := by
  apply Date1900.ofCivil?_iff_toCivil?.mp
  decide +kernel
private theorem excel1900_before_phantom : Date1900.toLabel? 59 = some (.date ⟨1900, 2, 28⟩) := by
  have civil : Date1900.toCivil? 59 = some ⟨1900, 2, 28⟩ :=
    Date1900.ofCivil?_iff_toCivil?.mp (by decide +kernel)
  simp [Date1900.toLabel?, civil]
private theorem excel1900_phantom : Date1900.toLabel? 60 = some .fictitiousLeapDay ∧
    Date1900.toEpochDay? 60 = none ∧ Date1900.toCivil? 60 = none :=
  ⟨rfl, rfl, rfl⟩
private theorem excel1900_rejects_invalid_civil : Date1900.ofCivil? ⟨1900, 2, 29⟩ = none := by
  decide +kernel
private theorem excel1900_skips_phantom : ∀ day, Date1900.ofEpochDay? day ≠ some 60 := by
  intro day encoded
  have decoded := Date1900.ofEpochDay?_iff_toEpochDay?.mp encoded
  change (none : Option Int) = some day at decoded
  cases decoded
private theorem excel1900_after_phantom : Date1900.toLabel? 61 = some (.date ⟨1900, 3, 1⟩) := by
  have civil : Date1900.toCivil? 61 = some ⟨1900, 3, 1⟩ :=
    Date1900.ofCivil?_iff_toCivil?.mp (by decide +kernel)
  simp [Date1900.toLabel?, civil]

-- Tight bounds, and the last day before the systems share a real date.
private theorem excel1904_negative : Date1904.toEpochDay? (-1) = none := by decide +kernel
private theorem excel1904_zero : Date1904.toCivil? 0 = some ⟨1904, 1, 1⟩ := by
  apply Date1904.ofCivil?_iff_toCivil?.mp
  decide +kernel
private theorem excel1904_serial_60 : Date1904.toCivil? 60 = some ⟨1904, 3, 1⟩ := by
  apply Date1904.ofCivil?_iff_toCivil?.mp
  decide +kernel
private theorem excel1900_last_date_before_overlap : Date1900.toCivil? 1461 = some ⟨1903, 12, 31⟩ := by
  apply Date1900.ofCivil?_iff_toCivil?.mp
  decide +kernel
private theorem excel1900_phantom_neighborhood_outside_overlap :
    to1904? 59 = none ∧ to1904? 60 = none ∧ to1904? 61 = none := by decide +kernel
private theorem excel_first_shared_date :
    to1904? 1461 = none ∧ to1904? 1462 = some 0 ∧ to1900? 0 = some 1462 := by decide +kernel
private theorem excel1904_negative_conversion : to1900? (-1) = none := by decide +kernel
private theorem excel1900_lower_civil_bound : Date1900.ofCivil? ⟨1899, 12, 31⟩ = none := by decide +kernel
private theorem excel1904_lower_civil_bound : Date1904.ofCivil? ⟨1903, 12, 31⟩ = none := by decide +kernel
private theorem excel_last_date : Date1900.ofCivil? ⟨9999, 12, 31⟩ = some 2958465 ∧
    Date1904.ofCivil? ⟨9999, 12, 31⟩ = some 2957003 := by decide +kernel
private theorem excel_last_shared_date :
    to1904? 2958465 = some 2957003 ∧ to1900? 2957003 = some 2958465 := by decide +kernel
private theorem excel_above_last_date : to1904? 2958466 = none ∧ to1900? 2957004 = none ∧
    Date1900.toLabel? 2958466 = none := by decide +kernel

-- Microsoft's date-systems example, a genuine century leap day, and 2100.
private theorem excel_microsoft_example : Date1900.ofCivil? ⟨2011, 7, 5⟩ = some 40729 ∧
    Date1904.ofCivil? ⟨2011, 7, 5⟩ = some 39267 := by decide +kernel
private theorem excel_real_century_leap_day : Date1900.ofCivil? ⟨2000, 2, 29⟩ = some 36585 ∧
    Date1904.ofCivil? ⟨2000, 2, 29⟩ = some 35123 := by decide +kernel
private theorem excel_common_century : Date1900.ofCivil? ⟨2100, 2, 29⟩ = none ∧
    Date1904.ofCivil? ⟨2100, 2, 29⟩ = none := by decide +kernel

-- Azure's observed expiry candidate and adjacent dates. The bounds are
-- deliberate model parameters on the input, independent of the incident date.
private theorem azure_incident_candidate :
    Azure2012.expiryCandidate ⟨2012, 2, 29⟩ = ⟨2013, 2, 29⟩ := rfl
private theorem azure_incident_expiry : Azure2012.expiryEpochDay? ⟨2012, 2, 29⟩ = none := by
  decide +kernel
private theorem azure_february_28 : Azure2012.expiryEpochDay? ⟨2012, 2, 28⟩ = some 15764 := by
  decide +kernel
private theorem azure_march_1 : Azure2012.expiryEpochDay? ⟨2012, 3, 1⟩ = some 15765 := by
  decide +kernel
private theorem azure_leap_century : Azure2012.expiryEpochDay? ⟨2000, 2, 29⟩ = none := by decide +kernel
private theorem azure_invalid_input : Azure2012.expiryEpochDay? ⟨2100, 2, 29⟩ = none := by decide +kernel
private theorem azure_below_year_bound : Azure2012.expiryEpochDay? ⟨0, 12, 31⟩ = none := by decide +kernel
private theorem azure_first_year : Azure2012.expiryEpochDay? ⟨1, 1, 1⟩ = some (-718797) := by
  decide +kernel
private theorem azure_last_year : Azure2012.expiryEpochDay? ⟨9998, 12, 31⟩ = some 2932896 := by
  decide +kernel
private theorem azure_above_year_bound : Azure2012.expiryEpochDay? ⟨9999, 1, 1⟩ = none := by decide +kernel

end Silmaril.Numeric.HistoricalLeapYear.Tests
