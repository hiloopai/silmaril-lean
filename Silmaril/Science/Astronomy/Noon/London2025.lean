module

import Silmaril.Science.Astronomy.Noon.Thms
import Silmaril.Numeric.TimeZone.Named.Defs
import Mathlib.Tactic.NormNum
-- Expose the standard calendar definitions to kernel reduction in these fixtures.
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

/-! # Two civil noons at the prime meridian, using IANA tzdata 2025b -/

namespace Silmaril.Science.Astronomy.Noon.London2025

open Silmaril.Numeric.TimeZone
open Silmaril.Numeric.Gregorian (CivilDate)

noncomputable section

private def london : NamedZone where
  name := "Europe/London"
  start := ⟨1735689600⟩
  stop := ⟨1767225600⟩
  initialOffsetSeconds := 0
  transitions := [⟨⟨1743296400⟩, 3600⟩, ⟨⟨1761440400⟩, 0⟩]
  ordered := by decide +kernel

private def fixed : Rules := .fixed (Offset.ofSeconds 0)
private def january : CivilDate := ⟨2025, 1, 15⟩
private def july : CivilDate := ⟨2025, 7, 15⟩

private def coordinates (rules : Rules) (date : CivilDate) : Option (Int × Int) := do
  let wall ← (⟨date, nanosecondsPerDay / 2⟩ : CivilReading).toWall?
  let civil ← rules.resolve? wall .unique
  return (wall.ticks, civil.ticks)

private def meanDifference? (rules : Rules) (date : CivilDate) : Option ℝ :=
  (coordinates rules date).map fun (wall, nominal) =>
    let target : ℝ := (wall : ℝ) / 1000000000
    let instant : ℝ := (nominal : ℝ) / 1000000000
    let day : DayAssociation := ⟨target, 0, 0⟩
    let civil : CivilCandidate day.civilTarget :=
      ⟨instant, target - instant, by rw [add_comm instant, sub_add_cancel]⟩
    signedDifference civil ((SolarModel.mean (fun _ => 0)).frozenNoon day instant)

example : meanDifference? fixed january = some 0 := by
  have h : coordinates fixed january = some (1736942400000000000, 1736942400000000000) := by decide +kernel
  norm_num [meanDifference?, h, signedDifference, SolarModel.frozenNoon, SolarModel.mean,
    DayAssociation.solarTarget, longitudeSeconds]

example : meanDifference? fixed july = some 0 := by
  have h : coordinates fixed july = some (1752580800000000000, 1752580800000000000) := by decide +kernel
  norm_num [meanDifference?, h, signedDifference, SolarModel.frozenNoon, SolarModel.mean,
    DayAssociation.solarTarget, longitudeSeconds]

example : meanDifference? london.rules january = some 0 := by
  have h : coordinates london.rules january = some (1736942400000000000, 1736942400000000000) := by decide +kernel
  norm_num [meanDifference?, h, signedDifference, SolarModel.frozenNoon, SolarModel.mean,
    DayAssociation.solarTarget, longitudeSeconds]

example : meanDifference? london.rules july = some (-3600) := by
  have h : coordinates london.rules july = some (1752580800000000000, 1752577200000000000) := by decide +kernel
  norm_num [meanDifference?, h, signedDifference, SolarModel.frozenNoon, SolarModel.mean,
    DayAssociation.solarTarget, longitudeSeconds]

end

end Silmaril.Science.Astronomy.Noon.London2025
