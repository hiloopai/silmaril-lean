module

public import Silmaril.Formats.Sqlite.DateTime.Defs
import Silmaril.Numeric.Gregorian.AlgorithmBridge.Thms

/-! Exact iJD grid and selected fixed-input normalization laws. -/

public section

namespace Silmaril.Formats.Sqlite.DateTime

open Numeric.Gregorian (CivilDate daysInMonth_eq)

/-- The SQLite iJD interval includes both endpoints. -/
theorem validIJD_iff (jd : IJD) : validIJD jd = true ↔ 0 ≤ jd ∧ jd ≤ maxIJD := by
  simp [validIJD]

theorem midnight_epoch : midnight 0 = unixEpoch := rfl

theorem noonOffset_eq_halfDay : noonOffset * 2 = msPerDay := rfl

theorem unixEpoch_noon_grid : unixEpoch + noonOffset = 2440588 * msPerDay := rfl

theorem splitIJD_min : splitIJD 0 = (-2440588, noonOffset) := rfl

theorem splitIJD_max : splitIJD maxIJD = (2932896, msPerDay - 1) := rfl

/-- Signed epoch days always leave a nonnegative within-day remainder. -/
theorem splitIJD_millisecond_bounds (jd : IJD) :
    0 ≤ (splitIJD jd).2 ∧ (splitIJD jd).2 < msPerDay := by
  simp only [splitIJD, msPerDay]
  omega

/-- Splitting iJD retains all information down to the millisecond. -/
theorem splitIJD_reconstruct (jd : IJD) : midnight (splitIJD jd).1 + (splitIJD jd).2 = jd := by
  simp only [splitIJD, midnight, Int.add_assoc, Int.ediv_mul_add_emod]
  rw [Int.add_comm, Int.sub_add_cancel]

theorem splitIJD_midnight_add (day ms : Int) (h₀ : 0 ≤ ms) (h₁ : ms < msPerDay) :
    splitIJD (midnight day + ms) = (day, ms) := by
  simp only [splitIJD, midnight, msPerDay] at h₁ ⊢
  apply Prod.ext <;> omega

/-- Each signed minute of the input timezone is exactly 60,000 iJD ticks. -/
theorem timezoneOffset_exact (jd : IJD) (minutes : Int) :
    jd - applyTimezoneOffset jd minutes = 60000 * minutes := by
  rw [applyTimezoneOffset, Int.sub_sub_self, Int.mul_comm]

theorem timezoneOffset_subminute (jd : IJD) (minutes : Int) :
    applyTimezoneOffset jd minutes % 60000 = jd % 60000 := by
  exact Int.sub_mul_emod_self_right ..

/-- A time-only midnight parse leaves the date absent and hour 24 pending. -/
theorem parse_time_only_midnight :
    (parseFixedText "24:00").map (fun s => (s.ymd.isNone, s.hms.map (·.hour))) =
      some (true, some 24) := by decide +kernel

/-- The fixed parser keeps the overflowing day until the final range check. -/
theorem parse_day_overflow :
    (parseFixedText "2023-02-31").bind (·.ymd) = some ⟨2023, 2, 31⟩ := by decide +kernel

/-- Time-only parsing retains the maximum suffix offset in minutes. -/
theorem parse_time_only_offset :
    (parseFixedText "12:00+14:59").map (·.tzMinutes) = some 899 := by decide +kernel

/-- A one-argument call with the iJD for February 31, 2023 renders March 3. -/
theorem normalize_day_overflow :
    (({ iJD := some (midnight 19419), ymd := some ⟨2023, 2, 31⟩ } : DateState).finish 1).map
      (·.computeYMD.ymd) = .ok (some ⟨2023, 3, 3⟩) := by
  change Except.ok (some (CivilDate.ofEpochDay 19419)) = .ok (some ⟨2023, 3, 3⟩)
  congr 2
  simp [CivilDate.ofEpochDay_eq_iff_march, CivilDate.Valid, daysInMonth_eq]

end Silmaril.Formats.Sqlite.DateTime
