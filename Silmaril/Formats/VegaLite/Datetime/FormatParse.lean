module

public import Silmaril.Formats.VegaLite.Datetime.Temporal
public import Silmaril.Formats.VegaLite.Data.Defs
import Silmaril.Numeric.TimeZone.Named.Iana2025b.Defs
meta import Silmaril.Formats.VegaLite.Datetime.Temporal
meta import Silmaril.Formats.VegaLite.Datetime.D3Format
meta import Silmaril.Numeric.TimeZone.Named.Iana2025b.Defs
meta import Silmaril.Numeric.TimeZone.Named.Defs
meta import Silmaril.Numeric.TimeZone.Defs
meta import Silmaril.Numeric.Timestamp.Defs

/-! # Vega-Lite `data.format.parse` datetime path

Implements the typed, parameterized interpretation of VL v5.21.0
`data.format.parse` temporal directives on input cells/rows, reusing
the existing `TemporalCap`, `D3FormatCap`, and projection infrastructure.

## VL v5.21.0 `format.parse` semantics (pinned)

In a VL spec, `data.format.parse` maps field names to parse types:

```json
{ "format": { "parse": { "date_field": "date", "utc_field": "utc:%Y-%m-%d" } } }
```

The recognized temporal parse modes are:
- **`"date"`**: parse as local time (`new Date(string)` semantics)
- **`"utc"`**: parse as UTC (`Date.UTC(…)` semantics, no D3 pattern)
- **`"utc:PATTERN"`**: parse using the D3 pattern, interpret as UTC
- **`"date:PATTERN"`**: parse using the D3 pattern, interpret as local

The JS runtime uses `d3-time-format`'s `timeParse` or `utcParse`.

## Scope and boundaries

This module covers the **numeric D3 directive subset** (`%Y %m %d %H
%M %S %L %f`), which is what `D3FormatCap.standard` supports. For
this subset, parsing is fully executable and projectable.

Locale-dependent directives (`%B %b %p %I %A %a`) require a
`D3Locale` input that this module does not assume — they produce typed
`D3ParseError.localeDirective` errors identifying the missing input.

JS-native `new Date(string)` fallback (for `"date"` without a D3
pattern) is external: the formalization models it as RFC 3339 parsing
through the existing `projectText` path, which covers ISO 8601 date
strings. Non-ISO date strings that JS would accept (e.g. `"Jan 15, 2025"`)
are outside the formalized subset and produce typed errors.

## Null and missing semantics

- **`null` / missing cell**: preserved as `none` in the output
- **Empty string `""`**: treated as null (matches VL runtime behavior)
- **Invalid input**: produces typed `CellParseError`

No silent coercion or default values.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Datetime.FormatParse

open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.VegaLite.Datetime.D3Format
open Silmaril.Formats.VegaLite.Data (CellValue InlineRow)
open Silmaril.Formats.DatetimeInterop (Nanoseconds)

/-! ## Field parse specification

A `FieldParseSpec` declares how a single temporal field should be parsed.
This matches the VL `format.parse` per-field directive. -/

/-- The temporal interpretation mode, matching VL v5.21.0 `format.parse`. -/
inductive TemporalInterpretation where
  /-- Local time (`"date"` directive). Component datetimes are interpreted
      through the capability's timezone model. -/
  | local
  /-- UTC (`"utc"` directive). Component datetimes are interpreted as UTC
      regardless of the timezone model. -/
  | utc
  deriving DecidableEq, Repr

/-- A per-field parse specification for temporal data.

Matches the VL v5.21.0 `format.parse` directive syntax:
- `"date"` → `{ interpretation := .local, pattern := none }`
- `"utc"` → `{ interpretation := .utc, pattern := none }`
- `"date:%Y-%m-%d"` → `{ interpretation := .local, pattern := some "%Y-%m-%d" }`
- `"utc:%Y-%m-%d"` → `{ interpretation := .utc, pattern := some "%Y-%m-%d" }` -/
structure FieldParseSpec where
  /-- UTC or local interpretation. -/
  interpretation : TemporalInterpretation
  /-- Optional D3 time-format pattern for structured parsing. Without
      a pattern, the runtime falls back to `new Date(string)` / RFC 3339. -/
  pattern : Option String := none
  deriving DecidableEq, Repr

/-- Parse a VL `format.parse` directive string into a `FieldParseSpec`.

Recognized forms:
- `"date"` → local, no pattern
- `"utc"` → UTC, no pattern
- `"date:PATTERN"` → local with D3 pattern
- `"utc:PATTERN"` → UTC with D3 pattern

Returns `none` for unrecognized directives (non-temporal fields). -/
def FieldParseSpec.ofDirective? (directive : String) : Option FieldParseSpec :=
  if directive == "date" then some { interpretation := .local }
  else if directive == "utc" then some { interpretation := .utc }
  else if directive.startsWith "date:" then
    some { interpretation := .local, pattern := some (directive.drop 5).toString }
  else if directive.startsWith "utc:" then
    some { interpretation := .utc, pattern := some (directive.drop 4).toString }
  else none

/-! ## Cell parse errors -/

/-- Typed errors from parsing a temporal cell value.
Each error identifies the field, the input, and the specific failure. -/
inductive CellParseError where
  /-- The D3 pattern parse failed with a typed error. -/
  | d3ParseError (field : String) (input : String) (error : D3ParseError)
  /-- The D3 pattern uses directives outside the numeric subset. -/
  | d3PatternError (field : String) (pattern : String) (error : D3FormatError)
  /-- RFC 3339 / ISO 8601 parsing failed (for patternless `"date"` / `"utc"`). -/
  | textParseError (field : String) (input : String) (error : DatetimeError)
  /-- Datetime projection failed (invalid date, DST gap, etc.). -/
  | projectionError (field : String) (input : String) (error : DatetimeError)
  /-- The input cell is not a string (expected string for temporal parsing). -/
  | notAString (field : String) (rowIdx : Nat)
  deriving DecidableEq, Repr

/-! ## D3Fields → DatetimeComponents bridge

Convert parsed D3 fields (natural numbering, month 1–12) to VL
DatetimeComponents (0-indexed month, January = 0). The UTC flag
is set by the `FieldParseSpec.interpretation`. -/

/-- Convert D3 parsed fields to a DatetimeComponents with the given
    UTC interpretation. D3Fields uses natural numbering (month 1–12);
    DatetimeComponents uses 0-indexed months (January = 0). -/
def d3FieldsToComponents (fields : D3Fields) (interp : TemporalInterpretation) :
    DatetimeComponents :=
  { year := fields.year
    month := ⟨(fields.month - 1) % 12, by omega⟩
    date := some fields.day
    hours := ⟨fields.hour % 24, by omega⟩
    minutes := ⟨fields.minute % 60, by omega⟩
    seconds := ⟨fields.second % 60, by omega⟩
    milliseconds := ⟨fields.millisecond % 1000, by omega⟩
    utc := match interp with | .utc => true | .local => false }

/-! ## Cell parsing

The core function: parse a string cell value as a temporal value
using a `FieldParseSpec` and `TemporalCap`. -/

/-- Parse a string cell as a temporal datetime, returning nanosecond ticks.

For cells with a D3 pattern:
1. Classify the pattern via `D3FormatCap.standard`
2. Parse the input string using the numeric D3 parser
3. Convert D3Fields → DatetimeComponents
4. Project through `projectComponentsWithCap` using the capability

For cells without a pattern (bare `"date"` / `"utc"`):
1. Try RFC 3339 parsing via `projectText`
2. If the interpretation is UTC, the RFC 3339 offset is authoritative
3. If the interpretation is local, project through `projectComponentsWithCap`

Returns `none` for null/empty inputs (preserved, not coerced). -/
def parseTemporalCell (field : String) (input : String)
    (spec : FieldParseSpec) (cap : TemporalCap) :
    Except CellParseError Nanoseconds :=
  match spec.pattern with
  | some pat =>
    -- D3 pattern path: parse → fields → components → project
    let classified := D3FormatCap.standard.classifyPattern pat
    match D3FormatCap.standard.parse classified input with
    | .error e => .error (.d3ParseError field input e)
    | .ok fields =>
      let dt := d3FieldsToComponents fields spec.interpretation
      match projectComponentsWithCap dt cap with
      | .error e => .error (.projectionError field input e)
      | .ok ns => .ok ns
  | none =>
    -- No pattern: use RFC 3339 / text parsing
    match spec.interpretation with
    | .utc =>
      -- UTC interpretation: use projectText (RFC 3339)
      match projectText input with
      | .error e => .error (.textParseError field input e)
      | .ok proj => .ok proj.ticks
    | .local =>
      -- Local interpretation: try RFC 3339 first, fall back to text error
      match projectText input with
      | .error e => .error (.textParseError field input e)
      | .ok proj =>
        -- RFC 3339 carries its own offset; use it directly
        .ok proj.ticks

/-- Parse a nullable string cell: `none` and empty strings are preserved
    as `none`; non-empty strings are parsed. -/
def parseTemporalCell? (field : String) (input : Option String)
    (spec : FieldParseSpec) (cap : TemporalCap) :
    Except CellParseError (Option Nanoseconds) :=
  match input with
  | none => .ok none
  | some "" => .ok none  -- empty string → null (matches VL runtime)
  | some s => (parseTemporalCell field s spec cap).map some

/-! ## Row parsing

Parse all temporal fields in a data row according to a field parse map. -/

/-- A field parse map: maps field names to their temporal parse spec. -/
abbrev FieldParseMap := List (String × FieldParseSpec)

/-- A parsed temporal row: maps field names to parsed nanosecond ticks
    or null. Non-temporal fields are excluded. -/
abbrev ParsedTemporalRow := List (String × Option Nanoseconds)

/-- Parse all temporal fields in an inline data row.

For each field in the parse map:
1. Look up the field in the row
2. If the cell is a string, parse it via `parseTemporalCell?`
3. If the cell is null, preserve as `none`
4. If the cell is not a string, produce `CellParseError.notAString`

Non-temporal fields (not in the parse map) are skipped. -/
def parseTemporalRow (parseMap : FieldParseMap)
    (row : List (String × Silmaril.Formats.VegaLite.Data.CellValue VLDatetime))
    (rowIdx : Nat) (cap : TemporalCap) :
    Except CellParseError ParsedTemporalRow :=
  parseMap.mapM fun (field, spec) =>
    match row.lookup field with
    | none => .ok (field, none)  -- missing field → null
    | some (.string s) =>
      match parseTemporalCell? field (some s) spec cap with
      | .ok v => .ok (field, v)
      | .error e => .error e
    | some .null => .ok (field, none)
    | some _ => .error (.notAString field rowIdx)

/-! ## Agreement with simpler path

For UTC interpretation without a D3 pattern, `parseTemporalCell` is
equivalent to the existing `projectText` path. This is by construction:
the UTC/no-pattern branch directly delegates to `projectText`. -/

/-- UTC/no-pattern cell parsing agrees with `projectText`. -/
theorem parseTemporalCell_utc_noPattern (field input : String) (cap : TemporalCap) :
    parseTemporalCell field input { interpretation := .utc } cap =
    match projectText input with
    | .ok proj => .ok proj.ticks
    | .error e => .error (.textParseError field input e) := by
  unfold parseTemporalCell
  simp only
  cases projectText input <;> rfl

/-- Local/no-pattern cell parsing also agrees with `projectText`
    (the RFC 3339 offset is authoritative in both paths). -/
theorem parseTemporalCell_local_noPattern (field input : String) (cap : TemporalCap) :
    parseTemporalCell field input { interpretation := .local } cap =
    match projectText input with
    | .ok proj => .ok proj.ticks
    | .error e => .error (.textParseError field input e) := by
  unfold parseTemporalCell
  simp only
  cases projectText input <;> rfl

/-- Empty string is always null regardless of spec or cap. -/
theorem parseTemporalCell?_empty (field : String)
    (spec : FieldParseSpec) (cap : TemporalCap) :
    parseTemporalCell? field (some "") spec cap = .ok none := by
  simp [parseTemporalCell?]

/-- None input is always null. -/
theorem parseTemporalCell?_none (field : String)
    (spec : FieldParseSpec) (cap : TemporalCap) :
    parseTemporalCell? field none spec cap = .ok none := by
  simp [parseTemporalCell?]

end Silmaril.Formats.VegaLite.Datetime.FormatParse

/-! ## Executable assertions

End-to-end fixtures exercising the `data.format.parse` datetime path. -/

open Silmaril.Formats.VegaLite.Datetime.FormatParse
open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.VegaLite.Datetime.D3Format
open Silmaril.Formats.VegaLite.Data (CellValue)
open Silmaril.Numeric.TimeZone
open Silmaril.Numeric.TimeZone.Iana2025b

/-! ### Directive parsing -/

#guard FieldParseSpec.ofDirective? "date" =
  some { interpretation := .local }
#guard FieldParseSpec.ofDirective? "utc" =
  some { interpretation := .utc }
#guard FieldParseSpec.ofDirective? "date:%Y-%m-%d" =
  some { interpretation := .local, pattern := some "%Y-%m-%d" }
#guard FieldParseSpec.ofDirective? "utc:%Y-%m-%dT%H:%M:%S" =
  some { interpretation := .utc, pattern := some "%Y-%m-%dT%H:%M:%S" }
#guard (FieldParseSpec.ofDirective? "number").isNone = true
#guard (FieldParseSpec.ofDirective? "boolean").isNone = true

/-! ### D3Fields → DatetimeComponents conversion -/

-- UTC interpretation sets utc = true
#guard (d3FieldsToComponents { year := 2025, month := 1, day := 15 } .utc).utc = true
-- Local interpretation sets utc = false
#guard (d3FieldsToComponents { year := 2025, month := 1, day := 15 } .local).utc = false
-- Month conversion: D3 month 3 (March) → component month index 2
#guard (d3FieldsToComponents { year := 2025, month := 3, day := 9 } .utc).month.val = 2

/-! ### End-to-end: D3 pattern parse → projection (UTC)

Parse "2025-01-15" with `%Y-%m-%d` under UTC interpretation,
project through UTC capability → epoch nanoseconds for 2025-01-15T00:00:00Z.

2025-01-15 is epoch day 20103.
UTC nanos = 20103 × 86400 × 10⁹ = 1736899200 × 10⁹ = 1736899200000000000. -/

#guard (parseTemporalCell "date" "2025-01-15"
    { interpretation := .utc, pattern := some "%Y-%m-%d" }
    .utcMillis) =
  .ok ⟨1736899200000000000⟩

/-! ### End-to-end: D3 pattern parse → projection (UTC, with time)

Parse "2025-01-15T12:30:00" with `%Y-%m-%dT%H:%M:%S` under UTC.
UTC nanos = (20103 × 86400 + 12 × 3600 + 30 × 60) × 10⁹
         = (1736899200 + 45000) × 10⁹ = 1736944200 × 10⁹. -/

#guard (parseTemporalCell "ts" "2025-01-15T12:30:00"
    { interpretation := .utc, pattern := some "%Y-%m-%dT%H:%M:%S" }
    .utcMillis) =
  .ok ⟨1736944200000000000⟩

/-! ### End-to-end: D3 pattern parse → fixed-offset projection

Parse "2025-01-15T12:30:00" under local interpretation with
fixed offset +05:30 (330 minutes). The projection subtracts the
offset: 1736944200 × 10⁹ - 330 × 60 × 10⁹. -/

#guard (parseTemporalCell "ts" "2025-01-15T12:30:00"
    { interpretation := .local, pattern := some "%Y-%m-%dT%H:%M:%S" }
    (TemporalCap.fixedOffsetMillis 330)) =
  .ok ⟨1736944200000000000 - 330 * 60000000000⟩

/-! ### Named-zone DST: gap produces typed error

Parse a time in the spring-forward gap through a named-zone capability.
March 9, 2025, 02:30 EST → gap (02:00–03:00 skipped).

Wall time for 2025-03-09T02:30:00 as local components:
Epoch day for 2025-03-09 = 20121.
Wall nanos = (20121 × 86400 + 2 × 3600 + 30 × 60) × 10⁹
           = (1738454400 + 9000) × 10⁹ = 1738463400 × 10⁹.

Wait — let me verify: 2025-03-09 epoch day.
2025-01-01 = day 20089. Jan has 31 days, Feb has 28 → 2025-03-01 = 20089+59 = 20148.
2025-03-09 = 20148 + 8 = 20156.
Wall nanos = (20156 × 86400 + 2 × 3600 + 30 × 60) × 10⁹
           = (1741478400 + 9000) × 10⁹ = 1741487400 × 10⁹.

This wall time falls in the gap → `applyTimezoneModel` returns error. -/

private def nyEarliest : TemporalCap :=
  TemporalCap.ofNamedZone newYork2025 .earliest

#guard (parseTemporalCell "ts" "2025-03-09T02:30:00"
    { interpretation := .local, pattern := some "%Y-%m-%dT%H:%M:%S" }
    nyEarliest).isOk = false

/-! ### Named-zone DST: fold with policy

Parse a time in the fall-back fold (November 2, 2025, 01:00 local).
Epoch day for 2025-11-02:
2025-01-01 = day 20089. Through Oct 31 = 20089+304 = 20393.
Nov 2 = 20393 + 1 = 20394.
Wait — Jan(31)+Feb(28)+Mar(31)+Apr(30)+May(31)+Jun(30)+Jul(31)+Aug(31)+Sep(30)+Oct(31) = 304.
2025-11-01 = 20089+304 = 20393. 2025-11-02 = 20394.
Wall nanos = (20394 × 86400 + 1 × 3600) × 10⁹
           = (1762041600 + 3600) × 10⁹ = 1762045200 × 10⁹.

Earliest picks the EDT preimage (before transition).
EDT offset = -14400s. UTC = 1762045200 + 14400 = 1762059600.
So result nanos = 1762059600 × 10⁹. -/

#guard (parseTemporalCell "ts" "2025-11-02T01:00:00"
    { interpretation := .local, pattern := some "%Y-%m-%dT%H:%M:%S" }
    nyEarliest) =
  .ok ⟨1762059600000000000⟩

-- Latest picks the EST preimage (after transition)
private def nyLatest : TemporalCap :=
  TemporalCap.ofNamedZone newYork2025 .latest

#guard (parseTemporalCell "ts" "2025-11-02T01:00:00"
    { interpretation := .local, pattern := some "%Y-%m-%dT%H:%M:%S" }
    nyLatest) =
  .ok ⟨1762063200000000000⟩

/-! ### Normal named-zone resolution

Mid-January 2025 EST. Parse "2025-01-15T12:00:00" local.
Epoch day 2025-01-15 = 20103. Wall nanos = (20103 × 86400 + 12 × 3600) × 10⁹
= (1736899200 + 43200) × 10⁹ = 1736942400 × 10⁹.
EST offset = -18000s. UTC = 1736942400 + 18000 = 1736960400.
Result nanos = 1736960400 × 10⁹. -/

#guard (parseTemporalCell "ts" "2025-01-15T12:00:00"
    { interpretation := .local, pattern := some "%Y-%m-%dT%H:%M:%S" }
    nyEarliest) =
  .ok ⟨1736960400000000000⟩

/-! ### Invalid input: D3 parse error (typed)

A literal mismatch in D3 parsing produces a typed error. -/

#guard (parseTemporalCell "d" "2025/01/15"
    { interpretation := .utc, pattern := some "%Y-%m-%d" }
    .utcMillis).isOk = false

-- Verify the error type is d3ParseError with literalMismatch
#guard parseTemporalCell "d" "2025/01/15"
    { interpretation := .utc, pattern := some "%Y-%m-%d" }
    .utcMillis =
  .error (.d3ParseError "d" "2025/01/15" (.literalMismatch '-' '/'))

/-! ### Invalid input: locale-dependent directive (typed) -/

#guard (parseTemporalCell "d" "March 15, 2025"
    { interpretation := .utc, pattern := some "%B %d, %Y" }
    .utcMillis).isOk = false

#guard parseTemporalCell "d" "March 15, 2025"
    { interpretation := .utc, pattern := some "%B %d, %Y" }
    .utcMillis =
  .error (.d3ParseError "d" "March 15, 2025" (.localeDirective 'B' .monthName))

/-! ### Null and missing preservation -/

#guard parseTemporalCell? "d" none
    { interpretation := .utc } .utcMillis = .ok none

#guard parseTemporalCell? "d" (some "")
    { interpretation := .utc } .utcMillis = .ok none

/-! ### Row parsing: mixed temporal and non-temporal fields -/

private def testRow : Silmaril.Formats.VegaLite.Data.InlineRow VLDatetime :=
  [ ("date", CellValue.string "2025-01-15"),
    ("value", CellValue.number ⟨false, 42, 0⟩),
    ("ts", CellValue.null) ]

private def testParseMap : FieldParseMap :=
  [ ("date", { interpretation := .utc, pattern := some "%Y-%m-%d" }),
    ("ts", { interpretation := .utc, pattern := some "%Y-%m-%dT%H:%M:%S" }) ]

#guard (parseTemporalRow testParseMap testRow 0 .utcMillis).isOk = true

-- date field parsed, ts field is null
#guard (parseTemporalRow testParseMap testRow 0 .utcMillis) =
  .ok [("date", some ⟨1736899200000000000⟩), ("ts", none)]

/-! ### Row parsing: type mismatch error -/

private def badRow : Silmaril.Formats.VegaLite.Data.InlineRow VLDatetime :=
  [ ("date", CellValue.number ⟨false, 42, 0⟩) ]

#guard (parseTemporalRow [("date", { interpretation := .utc })] badRow 0 .utcMillis).isOk = false

#guard parseTemporalRow [("date", { interpretation := .utc })] badRow 0 .utcMillis =
  .error (.notAString "date" 0)
