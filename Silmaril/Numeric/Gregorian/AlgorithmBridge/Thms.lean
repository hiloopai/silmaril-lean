module

public import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Numeric.Gregorian.AlgorithmBridge

/-!
# March coordinates for signed Gregorian epoch days

March is month zero and January and February belong to the preceding March year.
The era quotient and year-of-era remainder use Euclidean division, including for
negative March years. The offset 719468 places the Unix epoch at day zero.
See [Howard Hinnant's civil calendar algorithms](https://howardhinnant.github.io/date_algorithms.html#days_from_civil).
-/

public section

namespace Silmaril.Numeric.Gregorian.CivilDate

/-- Shifting the astronomical year by any signed number of Gregorian cycles preserves validity. -/
theorem valid_shift400_iff (date : CivilDate) (k : Int) :
    { date with year := date.year + 400 * k }.Valid ↔ date.Valid :=
  Proofs.Numeric.Gregorian.AlgorithmBridge.valid_shift400_iff date k

/-- Each Gregorian cycle adds 146097 days to a successful encoding. -/
theorem toEpochDay?_shift400 (date : CivilDate) (k : Int) :
    { date with year := date.year + 400 * k }.toEpochDay? =
      date.toEpochDay?.map (fun day => day + 146097 * k) :=
  Proofs.Numeric.Gregorian.AlgorithmBridge.toEpochDay?_shift400 date k

/-- Shifting the signed epoch day by whole cycles changes only the decoded year. -/
theorem ofEpochDay_shift400 (day k : Int) :
    ofEpochDay (day + 146097 * k) =
      { ofEpochDay day with year := (ofEpochDay day).year + 400 * k } := by
  apply ofEpochDay_toEpochDay?
  rw [toEpochDay?_shift400, toEpochDay?_ofEpochDay]
  rfl

/-- A valid date encodes to the day given by its March year, month and day within the era. -/
theorem toEpochDay?_eq_some_iff_march {date : CivilDate} {day : Int} :
    date.toEpochDay? = some day ↔
      date.Valid ∧ day =
        let marchYear := date.year - (if date.month ≤ 2 then 1 else 0)
        let marchMonth : Int := (date.month : Int) + (if date.month ≤ 2 then 9 else -3)
        let era := marchYear / 400
        let yearOfEra := marchYear % 400
        era * 146097 + 365 * yearOfEra + yearOfEra / 4 - yearOfEra / 100 +
          (153 * marchMonth + 2) / 5 + (date.day : Int) - 1 - 719468 :=
  Proofs.Numeric.Gregorian.AlgorithmBridge.toEpochDay?_eq_some_iff_march

/-- A valid date with the given March-coordinate day is the decoded civil date. -/
theorem ofEpochDay_eq_iff_march {date : CivilDate} {day : Int} :
    ofEpochDay day = date ↔
      date.Valid ∧ day =
        let marchYear := date.year - (if date.month ≤ 2 then 1 else 0)
        let marchMonth : Int := (date.month : Int) + (if date.month ≤ 2 then 9 else -3)
        let era := marchYear / 400
        let yearOfEra := marchYear % 400
        era * 146097 + 365 * yearOfEra + yearOfEra / 4 - yearOfEra / 100 +
          (153 * marchMonth + 2) / 5 + (date.day : Int) - 1 - 719468 := by
  rw [← toEpochDay?_eq_some_iff_march]
  exact ⟨fun h => h ▸ toEpochDay?_ofEpochDay day, ofEpochDay_toEpochDay?⟩

/-- The decoded date's March era is the quotient of the day measured from March 1 of year zero. -/
theorem ofEpochDay_march_era (day : Int) :
    (let date := ofEpochDay day
     (date.year - (if date.month ≤ 2 then 1 else 0)) / 400) = (day + 719468) / 146097 :=
  Proofs.Numeric.Gregorian.AlgorithmBridge.ofEpochDay_march_era day

end Silmaril.Numeric.Gregorian.CivilDate
