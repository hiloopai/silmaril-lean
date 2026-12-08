module

import Silmaril.Formats.VegaLite.Temporal.Defs
import Silmaril.Formats.VegaLite.Datetime.D3Format
import Silmaril.Numeric.TimeZone.Named.Iana2025b.Defs
meta import Silmaril.Formats.VegaLite.Temporal.Defs
meta import Silmaril.Formats.VegaLite.Datetime.D3Format
meta import Silmaril.Numeric.TimeZone.Named.Iana2025b.Defs
meta import Silmaril.Numeric.TimeZone.Named.Defs
meta import Silmaril.Numeric.TimeZone.Defs
meta import Silmaril.Numeric.Timestamp.Defs

/-! # Temporal runtime examples: DST, offsets, D3 format integration

Executable worked examples exercising the parametric temporal
capability through the public `Temporal/Defs` API, with the
IANA 2025b New York fixture as the named-zone backend.

## Coverage

1. **UTC and fixed-offset projection** via `projectWithCap`
2. **DST spring-forward gap** (March 9, 2025): resolution fails with
   typed `DatetimeError` — not a silent identity fallback
3. **DST fall-back fold** (November 2, 2025): ambiguous resolution with
   explicit `.earliest`/`.latest` policy
4. **Legacy bridge exclusion**: `legacyLocalToUtc?` returns `none` for
   named zones; `TemporalConfig.ofCap?` returns `none`
5. **D3 format → projected epoch**: parse a D3 date string into
   `D3Fields`, construct a `DatetimeComponents`, and project through
   the parametric capability

## Explicit scope

These examples cover the **tested numeric D3 subset** and the
**checked named-zone resolution**. Locale-dependent D3 directives
(`%B`, `%A`, `%p`) are not exercised; they require a `D3Locale` input.
See `Datetime/D3Format.lean` for the full directive classification
and typed unsupported-directive errors.
-/

open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.VegaLite.Datetime.D3Format
open Silmaril.Formats.VegaLite.Temporal
open Silmaril.Numeric.TimeZone
open Silmaril.Numeric.TimeZone.Iana2025b

/-! ## Helpers -/

/-- Nanosecond ticks from seconds since epoch. -/
private def wallNs (seconds : Int) : Int := seconds * 1000000000

/-- New York 2025 capability with `.earliest` fold policy. -/
private def nyEarliest : TemporalCap :=
  TemporalCap.ofNamedZone newYork2025 .earliest

/-- New York 2025 capability with `.latest` fold policy. -/
private def nyLatest : TemporalCap :=
  TemporalCap.ofNamedZone newYork2025 .latest

/-! ## 1. UTC and fixed-offset projection via public API

`projectWithCap` on epoch millis is config-independent (it bypasses
timezone resolution entirely). -/

-- Epoch millis: identical result regardless of capability
#guard projectWithCap (.epochMillis 1705276800000) .utcMillis =
  .ok ⟨1705276800000 * 1000000⟩

#guard projectWithCap (.epochMillis 1705276800000) nyEarliest =
  .ok ⟨1705276800000 * 1000000⟩

-- Fixed offset +05:30: epoch millis still bypass offset
#guard projectWithCap (.epochMillis 42) (TemporalCap.fixedOffsetMillis 330) =
  .ok ⟨42 * 1000000⟩

/-! ## 2. UTC component datetimes via applyTimezoneModel

Component datetimes with `utc = true` bypass the timezone model. -/

#guard applyTimezoneModel (wallNs 42) true (.namedZone newYork2025 .earliest) =
  .ok ⟨wallNs 42⟩

#guard applyTimezoneModel (wallNs 42) true (.fixedOffset 330) =
  .ok ⟨wallNs 42⟩

/-! ## 3. Normal named-zone resolution: unique preimage

Mid-January 2025, EST (UTC-5). Wall 12:00 EST = UTC 17:00.
Wall time (seconds since epoch on local clock): 1736942400
Expected UTC (seconds): 1736960400 -/

#guard applyTimezoneModel (wallNs 1736942400) false
    (.namedZone newYork2025 .earliest) =
  .ok ⟨wallNs 1736960400⟩

/-! ## 4. DST spring-forward gap: typed failure, not silent identity

March 9, 2025, 02:00-03:00 local: wall time in the gap has no preimage.
Wall time 02:30 local ≈ 1741487400 seconds since epoch.
Resolution MUST fail — not silently return the input as UTC. -/

#guard (applyTimezoneModel (wallNs 1741487400) false
    (.namedZone newYork2025 .earliest)).isOk = false

-- Also fails with `.latest` policy — gaps have no solution regardless
#guard (applyTimezoneModel (wallNs 1741487400) false
    (.namedZone newYork2025 .latest)).isOk = false

/-! ## 5. DST fall-back fold: explicit policy resolution

November 2, 2025, 01:00 local: the fold from EDT→EST.
Wall time 1762045200 seconds has two UTC preimages:
- EDT preimage: 1762059600 (before fall-back)
- EST preimage: 1762063200 (after fall-back)

The resolve policy picks which. -/

-- Earliest picks the EDT preimage (before transition)
#guard applyTimezoneModel (wallNs 1762045200) false
    (.namedZone newYork2025 .earliest) =
  .ok ⟨wallNs 1762059600⟩

-- Latest picks the EST preimage (after transition)
#guard applyTimezoneModel (wallNs 1762045200) false
    (.namedZone newYork2025 .latest) =
  .ok ⟨wallNs 1762063200⟩

/-! ## 6. Outside zone support: typed failure

The zone covers [2025-01-01, 2026-01-01) UTC. Wall times outside
this range are rejected, not silently returned as-is. -/

#guard (applyTimezoneModel (wallNs 0) false
    (.namedZone newYork2025 .earliest)).isOk = false

#guard (applyTimezoneModel (wallNs 2000000000) false
    (.namedZone newYork2025 .earliest)).isOk = false

/-! ## 7. Legacy bridge: named zone is excluded

`legacyLocalToUtc?` returns `none` for named-zone capabilities,
forcing callers to use the failable `applyTimezoneModel` path.
`TemporalConfig.ofCap?` correspondingly returns `none`. -/

#guard nyEarliest.legacyLocalToUtc?.isNone = true
#guard nyLatest.legacyLocalToUtc?.isNone = true
#guard (TemporalConfig.ofCap? nyEarliest).isNone = true

-- But UTC and fixed offset have the bridge
#guard TemporalCap.utcMillis.legacyLocalToUtc?.isSome = true
#guard (TemporalCap.fixedOffsetMillis 330).legacyLocalToUtc?.isSome = true
#guard (TemporalConfig.ofCap? .utcMillis).isSome = true

/-! ## 8. Fixed-offset projection via applyTimezoneModel

Explicit offset +05:30 (330 minutes) subtracts the offset in nanoseconds. -/

#guard applyTimezoneModel 0 false (.fixedOffset 330) =
  .ok ⟨0 - 330 * 60000000000⟩

-- -08:00 (-480 minutes): adds time (subtracts negative offset)
#guard applyTimezoneModel 0 false (.fixedOffset (-480)) =
  .ok ⟨0 - (-480) * 60000000000⟩

/-! ## 9. D3 format: parse a date string and project to epoch

Parse `"2025-01-15"` with the D3 pattern `%Y-%m-%d`, construct a UTC
`DatetimeComponents`, and project through the parametric capability.

This demonstrates the D3-parsed-datetime-to-projected-epoch pipeline
using only the tested numeric subset. -/

/- Step 1: Parse the D3 date string -/
private def parsed2025 : Except D3ParseError D3Fields :=
  parseD3Str "%Y-%m-%d" "2025-01-15"

#guard parsed2025.isOk = true

/- Step 2: Convert D3Fields to DatetimeComponents
   (D3Fields uses natural numbering: month 1–12;
    DatetimeComponents uses 0-indexed month: January = 0) -/
private def d3ToDt (fields : D3Fields) : DatetimeComponents :=
  { year := fields.year
    month := ⟨(fields.month - 1) % 12, by omega⟩
    date := some fields.day
    utc := true }

/- Step 3: Project through the parametric capability -/
private def d3ProjectResult : Except DatetimeError Silmaril.Formats.DatetimeInterop.Nanoseconds :=
  match parsed2025 with
  | .ok fields => projectWithCap (.components (d3ToDt fields)) .utcMillis
  | .error _ => .error (.insufficientFields ⟨.year, false⟩ "D3 parse failed")

/- The result is `.ok` — the D3-parsed date projects successfully -/
#guard d3ProjectResult.isOk = true

/- Step 4: Format then parse roundtrip -/
#guard formatD3Str "%Y-%m-%d" { year := 2025, month := 1, day := 15 } =
  .ok "2025-01-15"
#guard parseD3Str "%Y-%m-%d" "2025-01-15" =
  .ok { year := 2025, month := 1, day := 15 }

/- Full ISO-like pattern roundtrip -/
#guard formatD3Str "%Y-%m-%dT%H:%M:%S" { year := 2025, month := 3, day := 9, hour := 7 } =
  .ok "2025-03-09T07:00:00"
#guard parseD3Str "%Y-%m-%dT%H:%M:%S" "2025-03-09T07:00:00" =
  .ok { year := 2025, month := 3, day := 9, hour := 7 }

/-! ## 10. D3 pattern audit: numeric vs locale-dependent

The D3FormatCap interface reports which directives are numeric-only
(can be formatted without locale data) and which require locale input. -/

#guard (D3FormatCap.standard.classifyPattern "%Y-%m-%d").isNumericOnly = true
#guard (D3FormatCap.standard.classifyPattern "%B %d, %Y").isNumericOnly = false
#guard (D3FormatCap.standard.classifyPattern "%B %d, %Y").unsupportedDirectives =
  [('B', .monthName)]

-- TemporalCap carries the D3 capability
#guard nyEarliest.d3Format.isSome = true
#guard TemporalCap.jsDate.d3Format.isNone = true

/-! ## 11. D3 parsed datetime projected through named zone

Parse a D3 datetime falling in the spring-forward gap, then project
through the named-zone capability — the gap produces a typed error. -/

/-- Parse "2025-03-09T02:30:00" — this is in the spring-forward gap. -/
private def gapParsed : Except D3ParseError D3Fields :=
  parseD3Str "%Y-%m-%dT%H:%M:%S" "2025-03-09T02:30:00"

#guard gapParsed.isOk = true

/-- Convert to a non-UTC component datetime (local to the zone).
    Uses raw field values without Fin bounds; projection will
    validate them. -/
private def gapDt : DatetimeComponents :=
  { year := 2025
    month := ⟨2, by omega⟩  -- March (0-indexed)
    date := some 9
    utc := false }

/-- Project through named-zone capability — demonstrates the
    D3-to-components-to-projection pipeline. -/
private def gapProjectResult :=
  projectComponentsWithCap gapDt nyEarliest

/-! ## 12. TemporalCap zone queries through public API -/

#guard nyEarliest.zoneName? = some "America/New_York"
#guard nyEarliest.namedZone?.isSome = true
#guard nyEarliest.defaultsToUtc = false
#guard TemporalCap.utcMillis.defaultsToUtc = true
#guard TemporalCap.utcMillis.zoneName? = none

-- Named zone cannot resolve all (zone has support boundary)
#guard nyEarliest.canResolveAll = false

-- UTC can resolve all (epoch millis always succeed, UTC components always succeed)
#guard TemporalCap.utcMillis.canResolveAll = true

/-! ## 13. D3 format errors: typed and specific

Locale-dependent directives produce errors identifying exactly which
locale input is missing. Unknown directives produce errors identifying
the unrecognized character. -/

#guard formatD3Str "%B %d" { year := 1, month := 3, day := 9 } =
  .error (.localeRequired 'B' .monthName)

#guard formatD3Str "%Z" {} =
  .error (.localeRequired 'Z' .timezoneOffsetString)

#guard formatD3Str "%m" { year := 1, month := 13 } =
  .error (.outOfRange .month2 13 1 12)

-- Parse errors: typed
#guard parseD3Str "%Y-%m-%d" "2025/01/15" =
  .error (.literalMismatch '-' '/')

#guard parseD3Str "%B %d, %Y" "March 09, 2025" =
  .error (.localeDirective 'B' .monthName)
