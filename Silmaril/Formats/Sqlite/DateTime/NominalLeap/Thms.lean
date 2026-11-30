module

public import Silmaril.Formats.Sqlite.DateTime.NominalLeap.Defs
import Silmaril.Proofs.Formats.Sqlite.DateTime.NominalLeap.Elapsed

/-! # Exact elapsed-time comparison for ordinary UTC endpoints -/

public section

namespace Silmaril.Formats.Sqlite.DateTime.NominalLeap

open Silmaril.Numeric
open UnixClock (Schedule)

variable {history : LeapAdjustment.History}

/-- An ordinary label uses the shared uniform Gregorian Unix conversion. -/
theorem Label.civilToUnix_eq_some {label : Label} (h : label.Nominal) :
    UnixClock.civilToUnix? label.toCivil = some label.nominalSeconds :=
  Proofs.Formats.Sqlite.DateTime.NominalLeap.civilToUnix_eq_some h

/-- The physical reading is the signed UTC schedule's encoding of the same civil label. -/
theorem Endpoint.toTAI_eq_some (endpoint : Endpoint history) :
    history.schedule.toTAI? endpoint.label.toCivil = some endpoint.tai.seconds :=
  Proofs.Formats.Sqlite.DateTime.NominalLeap.toTAI_eq_some endpoint

/-- Every comparable instant is within the versioned history's half-open TAI window. -/
theorem Endpoint.tai_mem_domain (endpoint : Endpoint history) :
    endpoint.tai.seconds ∈ history.domain :=
  Proofs.Formats.Sqlite.DateTime.NominalLeap.tai_mem_domain endpoint

/-- The ordinary endpoint's nominal reading agrees with the right-edge sharp projection. -/
theorem Endpoint.sharp_tai (endpoint : Endpoint history) :
    history.schedule.sharp endpoint.tai.seconds = endpoint.label.nominalSeconds :=
  Proofs.Formats.Sqlite.DateTime.NominalLeap.sharp_tai endpoint

/-- An inserted leap label, including its fractional part, lies outside the ordinary day. -/
theorem Label.not_admitted_of_leapSecond {label : Label} (h : 86400 ≤ label.secondOfDay) :
    ¬ label.Admitted history :=
  fun ha => (not_lt_of_ge h) ha.nominal.ordinarySecond.2

/-- On a shortened UTC day the nominal final second has no physical endpoint. -/
theorem Label.not_admitted_of_deletedSecond {label : Label}
    (hadj : history.schedule.adjustment (label.day + 1) = -1)
    (h : 86399 ≤ label.secondOfDay) : ¬ label.Admitted history := by
  intro ha
  exact (not_lt_of_ge h) (by simpa [Schedule.dayLength, hadj] using ha.validUTC.2)

/-- The same crossings in TAI are strictly after the start and at or before the end. -/
theorem mem_crossedMidnights_iff (a b : Endpoint history) (d : Int) :
    d ∈ crossedMidnights history.schedule a.label.day b.label.day ↔
      d ∈ history.schedule.transitions ∧ a.tai.seconds < (history.schedule.midnight d : ℝ) ∧
        (history.schedule.midnight d : ℝ) ≤ b.tai.seconds :=
  Proofs.Formats.Sqlite.DateTime.NominalLeap.mem_crossedMidnights_iff a b d

/-- In day order, the correction is the sum of the signed changes at crossed midnights. -/
theorem netAdjustment_of_le (s : Schedule) {a b : Int} (h : a ≤ b) :
    netAdjustment s a b = ∑ d ∈ crossedMidnights s a b, (s.leap d).seconds :=
  Proofs.Formats.Sqlite.DateTime.NominalLeap.netAdjustment_of_le s h

/-- Reversing the interval negates the net adjustment. -/
theorem netAdjustment_swap (s : Schedule) (a b : Int) :
    netAdjustment s b a = -netAdjustment s a b :=
  Proofs.Formats.Sqlite.DateTime.NominalLeap.netAdjustment_swap s a b

/-- Physical TAI elapsed seconds minus exact SQLite nominal elapsed seconds.
    The signed sum applies in both orders and vanishes within a single day. -/
theorem elapsed_discrepancy (a b : Endpoint history) :
    physicalElapsed a b - nominalElapsed a.label b.label =
      (netAdjustment history.schedule a.label.day b.label.day : ℝ) :=
  Proofs.Formats.Sqlite.DateTime.NominalLeap.elapsed_discrepancy a b

/-- Each crossed adjustment has unit mass, so its unsigned count bounds the discrepancy. -/
theorem abs_elapsed_discrepancy_le (a b : Endpoint history) :
    |physicalElapsed a b - nominalElapsed a.label b.label| ≤
      (crossedMidnights history.schedule (min a.label.day b.label.day)
        (max a.label.day b.label.day)).card :=
  Proofs.Formats.Sqlite.DateTime.NominalLeap.abs_elapsed_discrepancy_le a b

/-- The physical duration between paired, admitted midnights is the nominal day count
    times 86400 seconds plus the signed crossing correction. -/
theorem midnight_elapsed (a b : Endpoint history)
    (ha : a.label.secondOfDay = 0) (hb : b.label.secondOfDay = 0) :
    physicalElapsed a b = ((b.label.day - a.label.day : Int) : ℝ) * 86400 +
      (netAdjustment history.schedule a.label.day b.label.day : ℝ) :=
  Proofs.Formats.Sqlite.DateTime.NominalLeap.midnight_elapsed a b ha hb

/-- Between consecutive, admitted midnights the correction is the new midnight's adjustment. -/
theorem consecutive_midnight_elapsed (a b : Endpoint history)
    (ha : a.label.secondOfDay = 0) (hb : b.label.secondOfDay = 0)
    (hday : b.label.day = a.label.day + 1) :
    physicalElapsed a b = 86400 + (history.schedule.adjustment b.label.day : ℝ) :=
  Proofs.Formats.Sqlite.DateTime.NominalLeap.consecutive_midnight_elapsed a b ha hb hday

/-- Express the paired-midnight discrepancy in exact uniform-day units. -/
theorem midnight_day_discrepancy (a b : Endpoint history)
    (ha : a.label.secondOfDay = 0) (hb : b.label.secondOfDay = 0) :
    physicalElapsed a b / 86400 - ((b.label.day - a.label.day : Int) : ℝ) =
      (netAdjustment history.schedule a.label.day b.label.day : ℝ) / 86400 :=
  Proofs.Formats.Sqlite.DateTime.NominalLeap.midnight_day_discrepancy a b ha hb

/-- Changing origin to exact Julian milliseconds scales nominal elapsed seconds by 1000. -/
theorem julianMilliseconds_elapsed (a b : Label) :
    b.julianMilliseconds - a.julianMilliseconds = 1000 * nominalElapsed a b :=
  Proofs.Formats.Sqlite.DateTime.NominalLeap.julianMilliseconds_elapsed a b

/-- The same elapsed discrepancy expressed in exact milliseconds. -/
theorem julianMilliseconds_discrepancy (a b : Endpoint history) :
    1000 * physicalElapsed a b - (b.label.julianMilliseconds - a.label.julianMilliseconds) =
      1000 * (netAdjustment history.schedule a.label.day b.label.day : ℝ) := by
  rw [julianMilliseconds_elapsed, ← mul_sub, elapsed_discrepancy]

end Silmaril.Formats.Sqlite.DateTime.NominalLeap
