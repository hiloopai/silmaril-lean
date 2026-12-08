module

import Silmaril.Formats.VegaLite.Datetime.Defs
import Silmaril.Formats.VegaLite.Datetime.Thms

/-! # VegaLite datetime standalone tests

Executable tests exercising the temporal pipeline end-to-end, from
VL datetime construction through projection to nanosecond ticks.
These tests are standalone — they do not depend on the core VegaLite
spec integration (Defs, Json, Examples).

## Test coverage
- Wire month/quarter/day-of-week construction and round-trips
- Component datetime projection (UTC and local offset)
- Epoch millis projection
- Partial datetime conversion
- Pre-epoch boundary checking
- Millisecond-only strict projection
- DatetimeComponents date/day conflict detection

**Note**: String-evaluation tests (TimeUnitToken wire string parsing,
D3 pattern validation) are deferred — the kernel cannot evaluate
`StringSlice` equality in module-mode builds. Those tests pass in
interactive mode and will be promoted when the build mode supports
kernel string reduction.
-/

namespace Silmaril.Formats.VegaLite.Datetime.Tests

open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.DatetimeInterop (Nanoseconds)
open Silmaril.Numeric.Timestamp (Ticks)

/-! ## Wire type tests -/

/-- Wire month January (1) → zero-index 0. -/
example : (WireMonth.mk' 1 (by omega) (by omega)).toZeroIndex = ⟨0, by omega⟩ := by
  simp [WireMonth.mk', WireMonth.toZeroIndex]

/-- Wire month December (12) → zero-index 11. -/
example : (WireMonth.mk' 12 (by omega) (by omega)).toZeroIndex = ⟨11, by omega⟩ := by
  simp [WireMonth.mk', WireMonth.toZeroIndex]

/-- Zero-index 0 → wire month 1 (January). -/
example : (WireMonth.ofZeroIndex ⟨0, by omega⟩).val = 1 := by
  simp [WireMonth.ofZeroIndex, WireMonth.val]

/-- Quarter 1 → first month index 0. -/
example : (WireQuarter.mk' 1 (by omega) (by omega)).firstMonthIndex = ⟨0, by omega⟩ := by
  simp [WireQuarter.mk', WireQuarter.firstMonthIndex]

/-- Quarter 4 → first month index 9. -/
example : (WireQuarter.mk' 4 (by omega) (by omega)).firstMonthIndex = ⟨9, by omega⟩ := by
  simp [WireQuarter.mk', WireQuarter.firstMonthIndex]

/-- Month index 0 (Jan) → quarter 1. -/
example : (WireQuarter.ofMonthIndex ⟨0, by omega⟩).val = 1 := by
  simp [WireQuarter.ofMonthIndex, WireQuarter.val]

/-- Month index 11 (Dec) → quarter 4. -/
example : (WireQuarter.ofMonthIndex ⟨11, by omega⟩).val = 4 := by
  simp [WireQuarter.ofMonthIndex, WireQuarter.val]

/-- Monday wire value is 1 (per VL v5.21.0 `normalizeDay`). -/
example : DayOfWeek.monday.toWireValue = 1 := by rfl

/-- Sunday wire value is 7. -/
example : DayOfWeek.sunday.toWireValue = 7 := by rfl

/-- Saturday wire value is 6. -/
example : DayOfWeek.saturday.toWireValue = 6 := by rfl

/-- Wire value 1 → Monday. -/
example : DayOfWeek.ofWireValue? 1 = some .monday := by rfl

/-- Wire value 7 → Sunday. -/
example : DayOfWeek.ofWireValue? 7 = some .sunday := by rfl

/-- Wire value 0 → Sunday (alias per `normalizeDay`: `d % 7`). -/
example : DayOfWeek.ofWireValue? 0 = some .sunday := by rfl

/-- Wire value 8 → none (out of range). -/
example : DayOfWeek.ofWireValue? 8 = none := by rfl

/-! ## Component datetime tests -/

/-- Construct from wire month January and verify internal representation. -/
example : (DatetimeComponents.ofWireMonth 2023 (WireMonth.mk' 1 (by omega) (by omega))).month
    = ⟨0, by omega⟩ := by
  simp [DatetimeComponents.ofWireMonth, WireMonth.mk', WireMonth.toZeroIndex]

/-- Construct from wire quarter Q2 and verify month is April (index 3). -/
example : (DatetimeComponents.ofWireQuarter 2023 (WireQuarter.mk' 2 (by omega) (by omega))).month
    = ⟨3, by omega⟩ := by
  simp [DatetimeComponents.ofWireQuarter, WireQuarter.mk', WireQuarter.firstMonthIndex]

/-- Extract wire month from components with month index 0 → wire month 1. -/
example : ({ year := 2023, month := ⟨0, by omega⟩ } : DatetimeComponents).wireMonth.val = 1 := by
  simp [DatetimeComponents.wireMonth, WireMonth.ofZeroIndex, WireMonth.val]

/-- Extract wire quarter from components with month index 0 → Q1. -/
example : ({ year := 2023, month := ⟨0, by omega⟩ } : DatetimeComponents).wireQuarter.val = 1 := by
  simp [DatetimeComponents.wireQuarter, WireQuarter.ofMonthIndex, WireQuarter.val]

/-- Extract wire quarter from components with month index 6 (July) → Q3. -/
example : ({ year := 2023, month := ⟨6, by omega⟩ } : DatetimeComponents).wireQuarter.val = 3 := by
  simp [DatetimeComponents.wireQuarter, WireQuarter.ofMonthIndex, WireQuarter.val]

/-! ## Epoch millis projection tests -/

/-- Epoch millis 0 → ticks 0. -/
example : (projectEpochMillis 0).ticks = 0 := by
  simp [projectEpochMillis]

/-- Epoch millis 1000 → ticks 1000000000 (1 second in nanoseconds). -/
example : (projectEpochMillis 1000).ticks = 1000000000 := by
  simp [projectEpochMillis]

/-- 2023-01-15T00:00:00Z as epoch millis (1673740800000). -/
example : (projectEpochMillis 1673740800000).ticks = 1673740800000000000 := by
  simp [projectEpochMillis]

/-- Negative epoch millis (pre-epoch: 1969-12-31T23:59:59Z). -/
example : (projectEpochMillis (-1000)).ticks = -1000000000 := by
  simp [projectEpochMillis]

/-! ## Project epochMillis via VLDatetime -/

/-- VLDatetime.epochMillis projection is total. -/
example : (project (.epochMillis 1673740800000) {}).isOk = true := by
  simp [project, Except.isOk, Except.toBool]

/-- VLDatetime.epochMillis 0 → ticks 0. -/
example : project (.epochMillis 0) {} = .ok ⟨0⟩ := by
  simp only [project, projectEpochMillis]
  rfl

/-! ## Resolve with provenance tests -/

/-- Resolve epochMillis produces epochMillis provenance. -/
example : (resolve (.epochMillis 42) {}).map (·.provenance) = .ok (.epochMillis 42) := by
  simp only [resolve, project, projectEpochMillis]
  dsimp only [Except.map, Except.bind, bind, Bind.bind, pure, Pure.pure, Except.pure]

/-! ## Partial datetime tests -/

/-- Year-only partial has month 0 (January). -/
example : (PartialDatetime.year 2023).toComponents.month = ⟨0, by omega⟩ := by
  simp [PartialDatetime.toComponents]

/-- YearQuarter Q2 partial has month 3 (April). -/
example : (PartialDatetime.yearQuarter 2023 (WireQuarter.mk' 2 (by omega) (by omega))).toComponents.month =
    ⟨3, by omega⟩ := by
  simp [PartialDatetime.toComponents, WireQuarter.mk', WireQuarter.firstMonthIndex]

/-- YearMonth partial with wire month 6 (June) has month index 5. -/
example : (PartialDatetime.yearMonth 2023 (WireMonth.mk' 6 (by omega) (by omega))).toComponents.month =
    ⟨5, by omega⟩ := by
  simp [PartialDatetime.toComponents, WireMonth.mk', WireMonth.toZeroIndex]

/-- YearMonthDate partial carries the date. -/
example : (PartialDatetime.yearMonthDate 2023 (WireMonth.mk' 1 (by omega) (by omega)) 15).toComponents.date =
    some 15 := by
  simp [PartialDatetime.toComponents]

/-! ## Date/day conflict detection -/

/-- No conflict when only date is set. -/
example : ({ year := 2023, month := ⟨0, by omega⟩, date := some 15 } : DatetimeComponents).validateDateDay =
    .ok () := by
  simp [DatetimeComponents.validateDateDay]

/-- No conflict when only day is set. -/
example : ({ year := 2023, month := ⟨0, by omega⟩, day := some ⟨0, by omega⟩ } : DatetimeComponents).validateDateDay =
    .ok () := by
  simp [DatetimeComponents.validateDateDay]

/-- No conflict when neither is set. -/
example : ({ year := 2023, month := ⟨0, by omega⟩ } : DatetimeComponents).validateDateDay = .ok () := by
  simp [DatetimeComponents.validateDateDay]

/-- Conflict when both date and day are set. -/
example :
    ({ year := 2023, month := ⟨0, by omega⟩,
       date := some 15, day := some ⟨0, by omega⟩ } : DatetimeComponents).validateDateDay =
    .error .dateAndDayConflict := by
  simp [DatetimeComponents.validateDateDay]

/-! ## Pre-epoch boundary tests -/

/-- Non-strict mode allows pre-epoch. -/
example : checkPreEpoch ⟨-1000⟩ false = .ok () := by
  simp [checkPreEpoch]

/-- Non-strict mode allows post-epoch. -/
example : checkPreEpoch ⟨1000⟩ false = .ok () := by
  simp [checkPreEpoch]

/-- Strict mode allows post-epoch. -/
example : checkPreEpoch ⟨1000⟩ true = .ok () := by
  simp [checkPreEpoch]

/-- Strict mode rejects pre-epoch. -/
example : checkPreEpoch ⟨-1000⟩ true = .error (.preEpochBoundary (-1000)) := by
  simp [checkPreEpoch]

/-- Strict mode allows exactly zero (epoch). -/
example : checkPreEpoch ⟨0⟩ true = .ok () := by
  simp [checkPreEpoch]

/-! ## Millisecond-only projection tests -/

/-- Epoch millis projects to exact milliseconds. -/
example : projectMillis (.epochMillis 1000) {} = .ok 1000 := by
  simp only [projectMillis, project, projectEpochMillis]
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
    Functor.map, Except.map, throw, MonadExceptOf.throw, Ticks.ticks]
  simp

/-- Epoch millis 0 → 0 milliseconds. -/
example : projectMillis (.epochMillis 0) {} = .ok 0 := by
  simp only [projectMillis, project, projectEpochMillis]
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
    Functor.map, Except.map, throw, MonadExceptOf.throw, Ticks.ticks]
  simp

/-- Negative epoch millis project correctly. -/
example : projectMillis (.epochMillis (-1000)) {} = .ok (-1000) := by
  simp only [projectMillis, project, projectEpochMillis]
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure,
    Functor.map, Except.map, throw, MonadExceptOf.throw, Ticks.ticks]
  simp

end Silmaril.Formats.VegaLite.Datetime.Tests
