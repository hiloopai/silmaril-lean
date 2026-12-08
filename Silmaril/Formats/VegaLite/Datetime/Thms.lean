module

import Silmaril.Formats.VegaLite.Datetime.Defs

/-! # VegaLite datetime bridge properties

Structural properties of the temporal bridge connecting VL datetime
representations to the existing `DatetimeInterop` / `Numeric.Timestamp`
formalization.
-/

namespace Silmaril.Formats.VegaLite.Datetime

open Silmaril.Formats.DatetimeInterop (Nanoseconds)
open Silmaril.Numeric.Timestamp (Ticks)

/-- Epoch millis projection is total (never fails). -/
theorem project_epochMillis_ok (ms : Int) (s : DatetimeStrategy) :
    (project (.epochMillis ms) s).isOk = true := by
  simp [project, Except.isOk, Except.toBool]

/-- Epoch millis projection preserves the millisecond value. -/
theorem projectEpochMillis_value (ms : Int) :
    (projectEpochMillis ms).ticks = ms * 1000000 := by
  simp [projectEpochMillis]

/-- The civil date conversion adds 1 to the VL 0-indexed month. -/
theorem DatetimeComponents.toCivilDate_month (dt : DatetimeComponents) :
    dt.toCivilDate.month = dt.month.val + 1 := by
  simp [DatetimeComponents.toCivilDate]

/-! ## Wire month round-trip -/

/-- Converting a zero-based index to a wire month and back yields the
original index. -/
theorem WireMonth.roundTrip_zeroIndex (idx : Fin 12) :
    (WireMonth.ofZeroIndex idx).toZeroIndex = idx := by
  simp [WireMonth.ofZeroIndex, WireMonth.toZeroIndex]

/-- Converting a wire month to a zero-based index and back yields the
original wire month. -/
theorem WireMonth.roundTrip_wireMonth (m : WireMonth) :
    WireMonth.ofZeroIndex m.toZeroIndex = m := by
  simp [WireMonth.ofZeroIndex, WireMonth.toZeroIndex]

/-! ## Wire quarter properties -/

/-- Quarter 1 starts at January (month index 0). -/
theorem WireQuarter.q1_firstMonth :
    (WireQuarter.mk' 1 (by omega) (by omega)).firstMonthIndex = ⟨0, by omega⟩ := by
  simp [WireQuarter.mk', WireQuarter.firstMonthIndex]

/-- Quarter 2 starts at April (month index 3). -/
theorem WireQuarter.q2_firstMonth :
    (WireQuarter.mk' 2 (by omega) (by omega)).firstMonthIndex = ⟨3, by omega⟩ := by
  simp [WireQuarter.mk', WireQuarter.firstMonthIndex]

/-- Quarter 3 starts at July (month index 6). -/
theorem WireQuarter.q3_firstMonth :
    (WireQuarter.mk' 3 (by omega) (by omega)).firstMonthIndex = ⟨6, by omega⟩ := by
  simp [WireQuarter.mk', WireQuarter.firstMonthIndex]

/-- Quarter 4 starts at October (month index 9). -/
theorem WireQuarter.q4_firstMonth :
    (WireQuarter.mk' 4 (by omega) (by omega)).firstMonthIndex = ⟨9, by omega⟩ := by
  simp [WireQuarter.mk', WireQuarter.firstMonthIndex]

/-! ## Day-of-week properties -/

/-- Day-of-week index round-trip. -/
theorem DayOfWeek.roundTrip_index (d : DayOfWeek) :
    DayOfWeek.ofIndex d.toIndex = d := by
  cases d <;> rfl

/-- Day-of-week wire value round-trip. -/
theorem DayOfWeek.roundTrip_wireValue (d : DayOfWeek) :
    DayOfWeek.ofWireValue? d.toWireValue = some d := by
  cases d <;> rfl

/-- Wire value is always in 1–7. -/
theorem DayOfWeek.wireValue_range (d : DayOfWeek) :
    1 ≤ d.toWireValue ∧ d.toWireValue ≤ 7 := by
  cases d <;> simp [DayOfWeek.toWireValue]

/-! ## Partial datetime properties -/

/-- A year-only partial converts to components with January and day 1. -/
theorem PartialDatetime.year_toComponents_month (y : Int) (utc : Bool) :
    (PartialDatetime.year y utc).toComponents.month = ⟨0, by omega⟩ := by
  simp [PartialDatetime.toComponents]

/-- A yearQuarter partial uses the quarter's first month. -/
theorem PartialDatetime.yearQuarter_toComponents_month (y : Int) (q : WireQuarter) (utc : Bool) :
    (PartialDatetime.yearQuarter y q utc).toComponents.month = q.firstMonthIndex := by
  simp [PartialDatetime.toComponents]

/-! ## Resolve provenance -/

/-- Resolving epoch millis records epochMillis provenance. -/
theorem resolve_epochMillis_provenance (ms : Int) (strategy : DatetimeStrategy) :
    (resolve (.epochMillis ms) strategy).map (·.provenance) = .ok (.epochMillis ms) := by
  simp [resolve, project, Except.map]

/-- Resolving a partial via resolvePartial records partial provenance. -/
theorem resolvePartial_provenance (pd : PartialDatetime) (strategy : DatetimeStrategy)
    (inst : ResolvedInstant) (h : resolvePartial pd strategy = .ok inst) :
    inst.provenance = .«partial» pd := by
  simp [resolvePartial] at h
  obtain ⟨a, ha, hinst⟩ := h
  rw [hinst]

/-! ## Pre-epoch check -/

/-- Pre-epoch check passes for non-negative ticks. -/
theorem checkPreEpoch_nonneg (ticks : Nanoseconds) (strict : Bool)
    (h : 0 ≤ ticks.ticks) :
    checkPreEpoch ticks strict = .ok () := by
  simp [checkPreEpoch]
  omega

/-- projectMillis is total for epoch millis inputs. -/
theorem projectMillis_epochMillis_ok (ms : Int) (s : DatetimeStrategy) :
    (projectMillis (.epochMillis ms) s).isOk = true := by
  simp only [projectMillis, project, projectEpochMillis]
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
    Functor.map, Except.map, throw, MonadExceptOf.throw, Ticks.ticks]
  simp [Int.mul_emod_left, Except.isOk, Except.toBool]

/-! ## Pre-epoch regression

Lean's `Int.emod` is Euclidean for positive divisors (remainder is non-negative),
so negative timestamps correctly borrow a day when needed. These regressions
verify `ticksToComponents` handles pre-epoch inputs. -/

/-- Pre-epoch decomposition: `ticksToComponents` on -1800 seconds (1969-12-31T23:30:00Z)
produces valid time-of-day components. -/
theorem ticksToComponents_preEpoch :
    let ticks : Nanoseconds := ⟨-1800000000000⟩  -- -1800 seconds
    let result := ticksToComponents ticks
    result.hours.val = 23 ∧ result.minutes.val = 30 ∧ result.seconds.val = 0 := by
  simp [ticksToComponents]

/-- Pre-epoch with fractional milliseconds: 1969-12-31T23:59:59.500Z
(500 ms before epoch). Verifies millisecond extraction works with
negative nanosecond ticks. -/
theorem ticksToComponents_preEpochFractional :
    let ticks : Nanoseconds := ⟨-500000000⟩  -- -0.5 seconds
    let result := ticksToComponents ticks
    result.hours.val = 23 ∧ result.minutes.val = 59 ∧
    result.seconds.val = 59 ∧ result.milliseconds.val = 500 := by
  simp [ticksToComponents]

end Silmaril.Formats.VegaLite.Datetime
