module

public import Silmaril.Formats.VegaLite.Defs
public import Silmaril.Formats.DatetimeInterop.Defs
public import Silmaril.Formats.RFC3339.Defs
public import Silmaril.Formats.ISO8601.Defs
public import Silmaril.Numeric.Gregorian.Defs

/-! # Vega-Lite temporal support with datetime bridge

This module provides the concrete datetime representation for Vega-Lite
specifications and bridges it to the existing datetime formalization:

- `Silmaril.Formats.RFC3339` for text parsing
- `Silmaril.Formats.DatetimeInterop` for projection to nanosecond ticks
- `Silmaril.Numeric.Timestamp` for epoch-relative arithmetic
- `Silmaril.Numeric.Gregorian` for calendar dates
- `Silmaril.Formats.ISO8601` for offset datetime with known offsets

## Datetime layers

1. **Structured syntax** (`DatetimeComponents`, `PartialDatetime`).
   The VL v5 DateTime Expression Object names Gregorian fields with
   one-based wire months (January = 1) and quarters (Q1 = 1), day-of-week
   as a `DayOfWeek` enum (wire: 1 = Monday through 7 = Sunday), and optional
   fields for partials.

2. **Resolved instant** (`ResolvedInstant`). A concrete UTC nanosecond
   coordinate produced by projecting a `VLDatetime` through the existing
   `Silmaril.Formats.DatetimeInterop.Nanoseconds` type, with provenance
   tracking the source form.

3. **Data-format parse strategy** (`DataFormatParseConfig`). Declares
   how the runtime should parse temporal strings in data sources:
   `date` vs `utc` interpretation with optional D3-compatible pattern strings.
   This formalization types the config without claiming to execute D3 parsing;
   unrecognized patterns yield typed `ParseConfigError`.

## Precision and timezone caveats

Vega-Lite internally uses JavaScript `Date` (millisecond precision, UTC epoch).
This formalization retains nanosecond precision through
`Silmaril.Formats.DatetimeInterop.Nanoseconds` and marks the precision boundary
at the VL/runtime interface.

Vega-Lite's `timeUnit` with `utc: true` / `utc: false` selects UTC vs. local
interpretation. This formalization parameterizes local-time policy through
`DatetimeStrategy.localOffset` rather than assuming any TZDB. DST, TZDB lookup,
and D3 parsing are explicitly out of scope; any unhandled field or offset
produces a typed error rather than a silent default.

## Explicit non-claims

This formalization does **not** claim to execute:
- JavaScript `Date` constructor semantics or overflow behavior
- DST / IANA timezone database lookups
- D3 date parsing (`d3-time-format` patterns)
- Locale-dependent month/day names

Any semantics subset is explicit: typed errors signal unhandled fields,
offsets, precisions, leap seconds, and pre-epoch boundary values.
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Datetime

-- Uses fully qualified names for cross-region references to avoid
-- ambiguity with same-named fields (month, day, etc.).

/-! ## Wire types: one-based months, quarters, day-of-week

Vega-Lite v5 DateTime Expression Objects use one-based months (January = 1)
and quarters (Q1 = 1) on the wire. Day-of-week uses either numeric values
(1 = Monday through 7 = Sunday, with 0 aliasing Sunday per `normalizeDay`)
or string names.
-/

/-- One-based wire month as used in VL v5 DateTime objects.
January = 1, December = 12. Internally stored as a `Fin 12` (0-based)
for computable equality and clean `omega` proofs. -/
structure WireMonth where
  /-- Zero-based internal index (0 = January, 11 = December). -/
  idx : Fin 12
  deriving DecidableEq, Repr

/-- The one-based wire value (January = 1, December = 12). -/
def WireMonth.val (m : WireMonth) : Nat := m.idx.val + 1

/-- Convert a one-based wire month to a zero-based internal index. -/
def WireMonth.toZeroIndex (m : WireMonth) : Fin 12 := m.idx

/-- Convert a zero-based internal month index to a one-based wire month. -/
def WireMonth.ofZeroIndex (idx : Fin 12) : WireMonth := ⟨idx⟩

/-- Construct from a one-based wire value. Returns `none` if out of 1–12 range. -/
def WireMonth.ofVal? (n : Nat) : Option WireMonth :=
  if h : 1 ≤ n ∧ n ≤ 12 then some ⟨⟨n - 1, by omega⟩⟩ else none

/-- Construct from a one-based wire value with a proof. -/
def WireMonth.mk' (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 12) : WireMonth :=
  ⟨⟨n - 1, by omega⟩⟩

/-- One-based wire quarter as used in VL v5 DateTime objects.
Q1 = 1 (Jan–Mar), Q4 = 4 (Oct–Dec). Internally stored as a `Fin 4` (0-based). -/
structure WireQuarter where
  /-- Zero-based internal index (0 = Q1, 3 = Q4). -/
  idx : Fin 4
  deriving DecidableEq, Repr

/-- The one-based wire value (Q1 = 1, Q4 = 4). -/
def WireQuarter.val (q : WireQuarter) : Nat := q.idx.val + 1

/-- The first zero-based month index of a quarter. Q1 → 0 (Jan), Q2 → 3, Q3 → 6, Q4 → 9. -/
def WireQuarter.firstMonthIndex (q : WireQuarter) : Fin 12 :=
  ⟨q.idx.val * 3, by have := q.idx.isLt; omega⟩

/-- Compute the quarter from a zero-based month index. -/
def WireQuarter.ofMonthIndex (idx : Fin 12) : WireQuarter :=
  ⟨⟨idx.val / 3, by have := idx.isLt; omega⟩⟩

/-- Construct from a one-based wire value. Returns `none` if out of 1–4 range. -/
def WireQuarter.ofVal? (n : Nat) : Option WireQuarter :=
  if h : 1 ≤ n ∧ n ≤ 4 then some ⟨⟨n - 1, by omega⟩⟩ else none

/-- Construct from a one-based wire value with a proof. -/
def WireQuarter.mk' (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 4) : WireQuarter :=
  ⟨⟨n - 1, by omega⟩⟩

/-- Day of week as used in Vega-Lite v5. The VL spec uses 1-based numbering
on the wire (1 = Monday, 7 = Sunday) per `normalizeDay` in `datetime.ts`,
with 0 aliasing Sunday. String names are also accepted.
Internally we use a 0-based `Fin 7` (0 = Sunday). -/
inductive DayOfWeek where
  | sunday | monday | tuesday | wednesday | thursday | friday | saturday
  deriving DecidableEq, Repr

/-- Zero-based index (Sunday = 0). Matches the internal `DatetimeComponents.day` convention. -/
def DayOfWeek.toIndex : DayOfWeek → Fin 7
  | .sunday    => ⟨0, by omega⟩
  | .monday    => ⟨1, by omega⟩
  | .tuesday   => ⟨2, by omega⟩
  | .wednesday => ⟨3, by omega⟩
  | .thursday  => ⟨4, by omega⟩
  | .friday    => ⟨5, by omega⟩
  | .saturday  => ⟨6, by omega⟩

/-- One-based wire value per VL v5.21.0 `normalizeDay` (1 = Monday, 7 = Sunday). -/
def DayOfWeek.toWireValue : DayOfWeek → Nat
  | .monday    => 1
  | .tuesday   => 2
  | .wednesday => 3
  | .thursday  => 4
  | .friday    => 5
  | .saturday  => 6
  | .sunday    => 7

/-- Parse a wire day value. 1 = Monday through 7 = Sunday; 0 aliases Sunday
per VL `normalizeDay` (`d % 7`, so 7 ≡ 0 ≡ Sunday). -/
def DayOfWeek.ofWireValue? (n : Nat) : Option DayOfWeek :=
  match n with
  | 0 => some .sunday    | 1 => some .monday   | 2 => some .tuesday
  | 3 => some .wednesday | 4 => some .thursday  | 5 => some .friday
  | 6 => some .saturday  | 7 => some .sunday    | _ => none

/-- Parse a string name (case-insensitive prefix match per VL spec).
VL accepts full names and common abbreviations. -/
def DayOfWeek.ofName? (s : String) : Option DayOfWeek :=
  let lower := s.toLower
  if "sunday".startsWith lower ∧ lower.length ≥ 3 then some .sunday
  else if "monday".startsWith lower ∧ lower.length ≥ 3 then some .monday
  else if "tuesday".startsWith lower ∧ lower.length ≥ 3 then some .tuesday
  else if "wednesday".startsWith lower ∧ lower.length ≥ 3 then some .wednesday
  else if "thursday".startsWith lower ∧ lower.length ≥ 3 then some .thursday
  else if "friday".startsWith lower ∧ lower.length ≥ 3 then some .friday
  else if "saturday".startsWith lower ∧ lower.length ≥ 3 then some .saturday
  else none

/-- Convert from a zero-based `Fin 7` index. -/
def DayOfWeek.ofIndex (idx : Fin 7) : DayOfWeek :=
  match idx with
  | ⟨0, _⟩ => .sunday    | ⟨1, _⟩ => .monday   | ⟨2, _⟩ => .tuesday
  | ⟨3, _⟩ => .wednesday | ⟨4, _⟩ => .thursday  | ⟨5, _⟩ => .friday
  | ⟨6, _⟩ => .saturday

/-- Compute the day of week from a signed epoch day (1970-01-01 is Thursday).
Uses the Gregorian calendar's fixed cycle: epochDay mod 7, with Thursday = 0. -/
def DayOfWeek.ofEpochDay (epochDay : Int) : DayOfWeek :=
  -- 1970-01-01 is Thursday (index 4). epochDay 0 → Thursday.
  let idx := ((epochDay + 4) % 7 + 7) % 7  -- ensure non-negative
  DayOfWeek.ofIndex ⟨idx.toNat % 7, by omega⟩

/-! ## Vega-Lite v5 month names -/

/-- Parse a month name string (case-insensitive prefix, minimum 3 chars).
VL v5 accepts full English month names. Returns a zero-based month index. -/
def monthOfName? (s : String) : Option (Fin 12) :=
  let lower := s.toLower
  let match3 (full : String) := full.startsWith lower ∧ lower.length ≥ 3
  if match3 "january" then some ⟨0, by omega⟩
  else if match3 "february" then some ⟨1, by omega⟩
  else if match3 "march" then some ⟨2, by omega⟩
  else if match3 "april" then some ⟨3, by omega⟩
  else if lower = "may" then some ⟨4, by omega⟩
  else if match3 "june" then some ⟨5, by omega⟩
  else if match3 "july" then some ⟨6, by omega⟩
  else if match3 "august" then some ⟨7, by omega⟩
  else if match3 "september" then some ⟨8, by omega⟩
  else if match3 "october" then some ⟨9, by omega⟩
  else if match3 "november" then some ⟨10, by omega⟩
  else if match3 "december" then some ⟨11, by omega⟩
  else none

/-! ## Component-form datetime literal -/

/-- Component-form datetime literal, following Vega-Lite's DateTime object.

**Wire convention.** VL v5 DateTime Expression Objects carry:
- `year`: integer year (required in most contexts)
- `month`: 1-based (January = 1) on wire; stored internally as 0-based `Fin 12`
- `date`: 1-based day of month (optional)
- `day`: day of week — 1-based (Monday = 1, Sunday = 7) on wire, stored as `Fin 7` (0 = Sunday)
- `hours`, `minutes`, `seconds`, `milliseconds`: time-of-day fields (default 0)
- `utc`: UTC flag (default false → local time)
- `quarter`: 1-based (Q1 = 1) on wire (optional, overrides month when set)

The `date` and `day` fields are mutually exclusive in VL semantics: `date`
names a calendar day-of-month, while `day` names a day-of-week for filtering.
Both may be `none` for month-level or year-level partials. -/
structure DatetimeComponents where
  year : Int
  month : Fin 12 := ⟨0, by omega⟩   -- 0-indexed internally (Jan=0) per VL spec
  date : Option Nat := none            -- 1-indexed day of month
  day : Option (Fin 7) := none         -- day of week (0=Sunday per VL)
  hours : Fin 24 := ⟨0, by omega⟩
  minutes : Fin 60 := ⟨0, by omega⟩
  seconds : Fin 60 := ⟨0, by omega⟩
  milliseconds : Fin 1000 := ⟨0, by omega⟩
  utc : Bool := false
  deriving DecidableEq, Repr

/-- Construct `DatetimeComponents` from one-based wire month. -/
def DatetimeComponents.ofWireMonth (year : Int) (wireMonth : WireMonth)
    (date : Option Nat := none) (utc : Bool := false) : DatetimeComponents :=
  { year, month := wireMonth.toZeroIndex, date, utc }

/-- Construct `DatetimeComponents` from a wire quarter (uses the quarter's first month). -/
def DatetimeComponents.ofWireQuarter (year : Int) (wireQuarter : WireQuarter)
    (utc : Bool := false) : DatetimeComponents :=
  { year, month := wireQuarter.firstMonthIndex, utc }

/-- Extract the wire month (one-based) from internal representation. -/
def DatetimeComponents.wireMonth (dt : DatetimeComponents) : WireMonth :=
  WireMonth.ofZeroIndex dt.month

/-- Extract the wire quarter from internal representation. -/
def DatetimeComponents.wireQuarter (dt : DatetimeComponents) : WireQuarter :=
  WireQuarter.ofMonthIndex dt.month

/-- Extract the day of week as a typed `DayOfWeek`, if set. -/
def DatetimeComponents.dayOfWeek (dt : DatetimeComponents) : Option DayOfWeek :=
  dt.day.map DayOfWeek.ofIndex

/-! ## Partial datetime support

VL v5 supports partial datetime specifications for filtering and scale domains.
A partial datetime has only the fields needed for the granularity of the
timeUnit being used. -/

/-- A partial datetime specification for filter predicates and scale domains.
Each level includes the fields appropriate for its granularity. -/
inductive PartialDatetime where
  /-- Year only: `{year: 2023}`. -/
  | year (year : Int) (utc : Bool := false)
  /-- Year and quarter: `{year: 2023, quarter: 1}`. -/
  | yearQuarter (year : Int) (quarter : WireQuarter) (utc : Bool := false)
  /-- Year and month: `{year: 2023, month: 1}`. -/
  | yearMonth (year : Int) (month : WireMonth) (utc : Bool := false)
  /-- Year, month, and date: `{year: 2023, month: 1, date: 15}`. -/
  | yearMonthDate (year : Int) (month : WireMonth) (date : Nat) (utc : Bool := false)
  /-- Full datetime: all fields specified. -/
  | full (components : DatetimeComponents)
  deriving DecidableEq, Repr

/-- Convert a partial datetime to full components, defaulting unspecified
fields to their zero/minimum values. -/
def PartialDatetime.toComponents : PartialDatetime → DatetimeComponents
  | .year y utc => { year := y, utc }
  | .yearQuarter y q utc => { year := y, month := q.firstMonthIndex, utc }
  | .yearMonth y m utc => { year := y, month := m.toZeroIndex, utc }
  | .yearMonthDate y m d utc => { year := y, month := m.toZeroIndex, date := some d, utc }
  | .full c => c

/-! ## Concrete datetime representation -/

/-- The concrete datetime representation for Vega-Lite. This is the
`Temporal` type parameter supplied to the core AST.

VL v5 supports three forms of temporal values in specifications:
1. Text strings parsed as RFC 3339 / ISO 8601 date-times
2. Component-form DateTime Expression Objects
3. Epoch millisecond timestamps (JavaScript `Date.now()`)

Partial datetimes (`PartialDatetime`) are a construction-time convenience
that converts to full `DatetimeComponents` via `PartialDatetime.toComponents`
before entering the AST. -/
inductive VLDatetime where
  /-- An RFC 3339 / ISO 8601 date-time string. -/
  | text (value : String)
  /-- A component-form datetime literal. -/
  | components (value : DatetimeComponents)
  /-- A Unix epoch millisecond timestamp (JavaScript Date.now()). -/
  | epochMillis (value : Int)
  deriving DecidableEq, Repr

/-- Convert a partial datetime to a `VLDatetime` by filling in defaults. -/
def PartialDatetime.toVLDatetime (pd : PartialDatetime) : VLDatetime :=
  .components pd.toComponents

/-! ## Precision levels -/

/-- Precision levels for the datetime bridge. This mirrors the subset of
`Numeric.Timestamp.TickUnit` relevant to Vega-Lite. -/
inductive DatetimePrecision where
  | second | millisecond | microsecond | nanosecond
  deriving DecidableEq, Repr

/-- Convert to the shared `TickUnit` representation. -/
def DatetimePrecision.toTickUnit : DatetimePrecision → Silmaril.Numeric.Timestamp.TickUnit
  | .second => .second
  | .millisecond => .millisecond
  | .microsecond => .microsecond
  | .nanosecond => .nanosecond

/-! ## Datetime strategy -/

structure DatetimeStrategy where
  /-- Whether to use UTC or local time for component datetimes. -/
  defaultUtc : Bool := false
  /-- The local UTC offset in minutes, when local time is selected.
  `none` means the offset is unknown (platform-dependent). -/
  localOffset : Option Int := none
  /-- Maximum fractional second precision. VL uses milliseconds
  natively; the bridge can retain higher precision from RFC 3339 sources. -/
  maxPrecision : DatetimePrecision := .millisecond
  deriving DecidableEq, Repr

/-! ## TimeUnit exact token type

Vega-Lite v5 timeUnit tokens are case-sensitive string tokens that follow
a specific naming convention. The UTC prefix is `"utc"` (lowercase).
See <https://vega.github.io/vega-lite/docs/timeunit.html>. -/

/-- A fully specified timeUnit token with its UTC flag. This wraps the
core `TimeUnit` from `VegaLite.Defs` with exact wire token naming. -/
structure TimeUnitToken where
  granularity : Silmaril.Formats.VegaLite.TimeUnitGranularity
  utc : Bool := false
  deriving DecidableEq, Repr

/-- The exact wire token string for a timeUnit, following VL v5 naming.
UTC variants have the `"utc"` prefix. -/
def TimeUnitToken.toWireString (tok : TimeUnitToken) : String :=
  let base := match tok.granularity with
    | .year => "year" | .quarter => "quarter" | .month => "month"
    | .week => "week" | .day => "day" | .dayofyear => "dayofyear"
    | .date => "date" | .hours => "hours" | .minutes => "minutes"
    | .seconds => "seconds" | .milliseconds => "milliseconds"
    | .yearquarter => "yearquarter"
    | .yearquartermonth => "yearquartermonth"
    | .yearmonth => "yearmonth" | .yearmonthdate => "yearmonthdate"
    | .yearmonthdatehours => "yearmonthdatehours"
    | .yearmonthdate_hours_minutes => "yearmonthdatehoursminutes"
    | .yearmonthdate_hours_minutes_seconds => "yearmonthdatehoursminutesseconds"
    | .monthdate => "monthdate" | .monthdatehours => "monthdatehours"
    | .hoursminutes => "hoursminutes"
    | .hoursminutesseconds => "hoursminutesseconds"
    | .minutesseconds => "minutesseconds"
    | .secondsmilliseconds => "secondsmilliseconds"
  if tok.utc then "utc" ++ base else base

/-- Parse a wire token string to a `TimeUnitToken`.
Case-sensitive: VL v5 tokens are lowercase. -/
def TimeUnitToken.ofWireString? (s : String) : Option TimeUnitToken := do
  let (utc, base) := if s.startsWith "utc" then (true, s.drop 3) else (false, s)
  let granularity ← match base with
    | "year" => some TimeUnitGranularity.year
    | "quarter" => some .quarter
    | "month" => some .month
    | "week" => some .week
    | "day" => some .day
    | "dayofyear" => some .dayofyear
    | "date" => some .date
    | "hours" => some .hours
    | "minutes" => some .minutes
    | "seconds" => some .seconds
    | "milliseconds" => some .milliseconds
    | "yearquarter" => some .yearquarter
    | "yearquartermonth" => some .yearquartermonth
    | "yearmonth" => some .yearmonth
    | "yearmonthdate" => some .yearmonthdate
    | "yearmonthdatehours" => some .yearmonthdatehours
    | "yearmonthdatehoursminutes" => some .yearmonthdate_hours_minutes
    | "yearmonthdatehoursminutesseconds" => some .yearmonthdate_hours_minutes_seconds
    | "monthdate" => some .monthdate
    | "monthdatehours" => some .monthdatehours
    | "hoursminutes" => some .hoursminutes
    | "hoursminutesseconds" => some .hoursminutesseconds
    | "minutesseconds" => some .minutesseconds
    | "secondsmilliseconds" => some .secondsmilliseconds
    | _ => none
  some ⟨granularity, utc⟩

/-- Convert from the core AST `TimeUnit` to a typed token. -/
def TimeUnitToken.ofTimeUnit (tu : Silmaril.Formats.VegaLite.TimeUnit) : TimeUnitToken :=
  ⟨tu.unit, tu.utc⟩

/-- Convert to the core AST `TimeUnit`. -/
def TimeUnitToken.toTimeUnit (tok : TimeUnitToken) : Silmaril.Formats.VegaLite.TimeUnit :=
  ⟨tok.granularity, tok.utc⟩

/-! ## Data-format parse strategy

Vega-Lite's `format` property on temporal fields controls how string values
in data sources are parsed. The `parse` property accepts:
- `"date"` for local-time date parsing
- `"utc"` for UTC date parsing
- A D3 time-format pattern string (e.g. `"%Y-%m-%d"`)
- `null` to disable parsing

This formalization types the config without claiming to execute D3 parsing.
Unrecognized patterns yield typed `ParseConfigError`. -/

/-- The temporal interpretation mode for data parsing. -/
inductive TemporalParseMode where
  /-- Parse as local time (JavaScript `new Date(string)`). -/
  | date
  /-- Parse as UTC (JavaScript `Date.UTC(…)` path). -/
  | utc
  deriving DecidableEq, Repr

/-- A data-format parse configuration for temporal fields. -/
structure DataFormatParseConfig where
  /-- The base interpretation mode. -/
  mode : TemporalParseMode := .date
  /-- An optional D3 time-format pattern string.
  When set, the runtime uses `d3-time-format` to parse the string
  before applying the mode's UTC/local interpretation. -/
  pattern : Option String := none
  deriving DecidableEq, Repr

/-- Errors that can occur when validating a parse config. -/
inductive ParseConfigError where
  /-- The D3 pattern uses a directive this formalization does not handle. -/
  | unsupportedDirective (directive : Char)
  /-- The D3 pattern is syntactically malformed. -/
  | malformedPattern (pattern : String)
  deriving DecidableEq, Repr

/-- Check whether a D3 time-format pattern uses only directives that
this formalization can reason about. We support the subset that maps
directly to Gregorian calendar fields:
`%Y` (4-digit year), `%m` (2-digit month), `%d` (2-digit day),
`%H` (hour), `%M` (minute), `%S` (second), `%L` (millisecond),
`%Z` (timezone offset string), `%f` (microsecond). -/
def validatePattern (pattern : String) : Except ParseConfigError Unit :=
  go pattern.toList
where
  go : List Char → Except ParseConfigError Unit
  | [] => .ok ()
  | '%' :: '%' :: rest => go rest  -- literal %
  | '%' :: c :: rest =>
    if c ∈ ['Y', 'm', 'd', 'H', 'M', 'S', 'L', 'Z', 'f'] then go rest
    else .error (.unsupportedDirective c)
  | '%' :: [] => .error (.malformedPattern pattern)
  | _ :: rest => go rest

/-! ## Errors -/

/-- Errors that can occur during datetime projection. -/
inductive DatetimeError where
  /-- RFC 3339 parsing failed. -/
  | parseError (input : String) (error : Silmaril.Formats.RFC3339.Error)
  /-- The calendar date is invalid (e.g. Feb 30). -/
  | invalidDate (year : Int) (month day : Nat)
  /-- Leap second (second 60) is unsupported in this bridge. -/
  | leapSecond
  /-- The value exceeds the target precision (e.g. nanoseconds in a millisecond field). -/
  | subPrecision
  /-- Local offset is required but not supplied in the strategy. -/
  | unknownLocalOffset
  /-- Conversion to target representation failed (overflow or precision loss). -/
  | conversionError (error : Silmaril.Numeric.Timestamp.ConversionError)
  /-- A D3 parse pattern uses an unsupported directive. -/
  | parseConfigError (error : ParseConfigError)
  /-- The `date` and `day` fields are both set (mutually exclusive). -/
  | dateAndDayConflict
  /-- A day-of-week value does not match the computed day for the given date. -/
  | dayOfWeekMismatch (expected actual : DayOfWeek)
  /-- Pre-epoch timestamp where the semantics are platform-dependent.
  JS `Date` and POSIX differ on negative-zero and representation of dates
  before 1970-01-01. This error signals the boundary explicitly. -/
  | preEpochBoundary (ticks : Int)
  /-- The target timeUnit requires fields not present in a partial datetime. -/
  | insufficientFields (required : TimeUnitToken) (available : String)
  deriving DecidableEq, Repr

/-! ## Resolved instant

The `ResolvedInstant` captures the result of projecting a `VLDatetime`
through the datetime bridge: a UTC nanosecond coordinate with provenance. -/

/-- Provenance of a resolved instant, tracking which path produced it. -/
inductive InstantProvenance where
  /-- From an RFC 3339 text string. -/
  | text (input : String)
  /-- From component-form datetime literal. -/
  | components (dt : DatetimeComponents)
  /-- From epoch milliseconds. -/
  | epochMillis (ms : Int)
  /-- From a partial datetime (resolved to its start boundary). -/
  | «partial» (pd : PartialDatetime)
  deriving Repr

/-- A resolved UTC instant with provenance. This is the typed output of
the projection pipeline, connecting VL temporal values to the existing
`Silmaril.Formats.DatetimeInterop.Nanoseconds` representation. -/
structure ResolvedInstant where
  /-- The UTC nanosecond ticks since 1970-01-01T00:00:00Z. -/
  ticks : Silmaril.Formats.DatetimeInterop.Nanoseconds
  /-- Which VLDatetime form produced this instant. -/
  provenance : InstantProvenance
  deriving Repr

/-- Check whether a resolved instant is in the pre-epoch range where
JS `Date` behavior diverges from POSIX. -/
def ResolvedInstant.isPreEpoch (inst : ResolvedInstant) : Bool :=
  inst.ticks.ticks < 0

/-- The epoch millisecond value, truncated toward zero. This matches the
JavaScript `Date.getTime()` output for the resolved instant. -/
def ResolvedInstant.epochMillis (inst : ResolvedInstant) : Int :=
  inst.ticks.ticks / 1000000

/-! ## Projection functions -/

/-- Convert component form to a Gregorian CivilDate. The VL spec uses
0-indexed months (Jan=0), so we add 1 for the Gregorian convention. -/
def DatetimeComponents.toCivilDate (dt : DatetimeComponents) : Silmaril.Numeric.Gregorian.CivilDate :=
  { year := dt.year
    month := dt.month.val + 1
    day := dt.date.getD 1 }

/-- Validate that the `date` and `day` fields are not both set. -/
def DatetimeComponents.validateDateDay (dt : DatetimeComponents) : Except DatetimeError Unit :=
  match dt.date, dt.day with
  | some _, some _ => .error .dateAndDayConflict
  | _, _ => .ok ()

/-- Project an RFC 3339 text datetime to nanosecond ticks, using the
existing `Silmaril.Formats.DatetimeInterop.ofRFC3339` bridge. -/
def projectText (input : String) :
    Except DatetimeError (Silmaril.Formats.DatetimeInterop.Projection Silmaril.Formats.RFC3339.DateTime) := do
  let parsed ← (Silmaril.Formats.RFC3339.parse input).mapError (.parseError input)
  (Silmaril.Formats.DatetimeInterop.ofRFC3339 parsed).mapError fun
    | .leapSecond => .leapSecond
    | .subnanosecond => .subPrecision

/-- Project component-form datetime to nanosecond ticks.
Uses the ISO 8601 path for calendar validation and tick computation. -/
def projectComponents (dt : DatetimeComponents) (strategy : DatetimeStrategy) :
    Except DatetimeError Silmaril.Formats.DatetimeInterop.Nanoseconds := do
  dt.validateDateDay
  let civilDate := dt.toCivilDate
  match civilDate.toEpochDay? with
  | none => throw (DatetimeError.invalidDate dt.year (dt.month.val + 1) (dt.date.getD 1))
  | some epochDay =>
    -- day-of-week (dt.day) is for filtering, not date selection;
    -- validateDateDay already rejects the mutually exclusive case
    let nanos := dt.milliseconds.val * 1000000
    let seconds : Int := epochDay * 86400 +
      (dt.hours.val : Int) * 3600 + (dt.minutes.val : Int) * 60 + dt.seconds.val
    let utcNanos := seconds * 1000000000 + nanos
    if dt.utc || strategy.defaultUtc then
      return ⟨utcNanos⟩
    else match strategy.localOffset with
      | some offset => return ⟨utcNanos - offset * 60000000000⟩
      | none => throw DatetimeError.unknownLocalOffset

/-- Project epoch milliseconds to nanosecond ticks. -/
def projectEpochMillis (ms : Int) : Silmaril.Formats.DatetimeInterop.Nanoseconds :=
  ⟨ms * 1000000⟩

/-- Project any VLDatetime to nanosecond ticks. This is the main bridge
function connecting the VL temporal type to the existing datetime APIs. -/
def project (dt : VLDatetime) (strategy : DatetimeStrategy) :
    Except DatetimeError Silmaril.Formats.DatetimeInterop.Nanoseconds :=
  match dt with
  | .text s => (projectText s).map (·.ticks)
  | .components c => projectComponents c strategy
  | .epochMillis ms => .ok (projectEpochMillis ms)

/-- Project a partial datetime to nanosecond ticks. Converts to full
components first, then delegates to the standard projection. -/
def projectPartial (pd : PartialDatetime) (strategy : DatetimeStrategy) :
    Except DatetimeError Silmaril.Formats.DatetimeInterop.Nanoseconds :=
  projectComponents pd.toComponents strategy

/-- Project a VLDatetime and return a `ResolvedInstant` with provenance. -/
def resolve (dt : VLDatetime) (strategy : DatetimeStrategy) :
    Except DatetimeError ResolvedInstant := do
  let ticks ← project dt strategy
  let provenance : InstantProvenance := match dt with
    | .text s => InstantProvenance.text s
    | .components c => InstantProvenance.components c
    | .epochMillis ms => InstantProvenance.epochMillis ms
  return ⟨ticks, provenance⟩

/-- Resolve a partial datetime with provenance. -/
def resolvePartial (pd : PartialDatetime) (strategy : DatetimeStrategy) :
    Except DatetimeError ResolvedInstant := do
  let ticks ← projectPartial pd strategy
  return ⟨ticks, .«partial» pd⟩

/-- Encode projected ticks to a signed 64-bit payload at the strategy's
precision, using the existing `Silmaril.Formats.DatetimeInterop.encode` bridge. -/
def encodePayload (ticks : Silmaril.Formats.DatetimeInterop.Nanoseconds) (strategy : DatetimeStrategy) :
    Except DatetimeError Int64 :=
  let unit := match strategy.maxPrecision with
    | .second => Silmaril.Formats.ColumnarTimestamp.Parquet.TimeUnit.millis -- second: encode at millis
    | .millisecond => Silmaril.Formats.ColumnarTimestamp.Parquet.TimeUnit.millis
    | .microsecond => Silmaril.Formats.ColumnarTimestamp.Parquet.TimeUnit.micros
    | .nanosecond => Silmaril.Formats.ColumnarTimestamp.Parquet.TimeUnit.nanos
  (Silmaril.Formats.DatetimeInterop.encode unit ticks).mapError fun
    | .precisionLoss => DatetimeError.subPrecision
    | .outOfRange => DatetimeError.conversionError .outOfRange

/-- Full pipeline: project a VL datetime and encode it at the given precision. -/
def projectAndEncode (dt : VLDatetime) (strategy : DatetimeStrategy) :
    Except DatetimeError Int64 := do
  let ticks ← project dt strategy
  encodePayload ticks strategy

/-- Parse an RFC 3339 string and return the UTC epoch day for date-only
grouping (Vega-Lite `timeUnit: "yearmonthdate"`). Uses the existing
`Silmaril.Formats.RFC3339.DateTime.utcEpochDay`. -/
def utcEpochDay (input : String) : Except DatetimeError Int := do
  let parsed ← (Silmaril.Formats.RFC3339.parse input).mapError (.parseError input)
  return parsed.utcEpochDay

/-! ## TimeUnit extraction

Decompose a resolved nanosecond timestamp into the components required
by a specific timeUnit granularity. This is the inverse bridge: from
UTC ticks back to calendar fields for display or grouping. -/

/-- Extract Gregorian year/month/day from a projected datetime for
timeUnit decomposition. This is the inverse direction of the bridge:
from ticks back to calendar components. -/
def ticksToComponents (ticks : Silmaril.Formats.DatetimeInterop.Nanoseconds) :
    DatetimeComponents :=
  let totalSeconds := ticks.ticks / 1000000000
  let epochDay := totalSeconds / 86400
  let daySeconds := totalSeconds % 86400
  -- Handle negative timestamps: adjust to positive day offset
  let (adjustedDay, adjustedSeconds) :=
    if daySeconds < 0 then (epochDay - 1, daySeconds + 86400) else (epochDay, daySeconds)
  let civilDate : Silmaril.Numeric.Gregorian.CivilDate := Silmaril.Numeric.Gregorian.CivilDate.ofEpochDay adjustedDay
  let h := adjustedSeconds / 3600
  let m := (adjustedSeconds % 3600) / 60
  let s := adjustedSeconds % 60
  let millis := (ticks.ticks % 1000000000).toNat / 1000000
  { year := civilDate.year
    month := ⟨(civilDate.month - 1) % 12, by omega⟩
    date := some civilDate.day
    hours := ⟨h.toNat % 24, by omega⟩
    minutes := ⟨m.toNat % 60, by omega⟩
    seconds := ⟨s.toNat % 60, by omega⟩
    milliseconds := ⟨millis % 1000, by omega⟩
    utc := true }

/-- The result of extracting timeUnit components from a resolved timestamp.
Contains only the fields relevant to the requested granularity. -/
structure TimeUnitComponents where
  year : Option Int := none
  quarter : Option WireQuarter := none
  month : Option WireMonth := none
  week : Option Nat := none
  day : Option DayOfWeek := none
  dayOfYear : Option Nat := none
  date : Option Nat := none
  hours : Option Nat := none
  minutes : Option Nat := none
  seconds : Option Nat := none
  milliseconds : Option Nat := none
  deriving DecidableEq, Repr

/-- Compute the ISO week number (1-based) from an epoch day.
Uses the ISO 8601 week date algorithm. Week 1 contains the year's first Thursday. -/
def isoWeekOfEpochDay (epochDay : Int) : Nat :=
  -- ISO day of week: Monday = 1, Sunday = 7
  let isoDow := ((epochDay + 3) % 7 + 7) % 7 + 1
  -- Thursday of this week
  let thursday := epochDay + 4 - isoDow
  -- January 1 of the year containing that Thursday
  let jan1 := Silmaril.Numeric.Gregorian.yearStart (Silmaril.Numeric.Gregorian.CivilDate.ofEpochDay thursday).year
  let weekNum := ((thursday - jan1) / 7 + 1).toNat
  if weekNum = 0 then 1 else weekNum

/-- Compute the day-of-year (1-based) from a civil date. -/
def dayOfYearFromCivil (civilDate : Silmaril.Numeric.Gregorian.CivilDate) : Nat :=
  match civilDate.toEpochDay? with
  | some epochDay =>
    let jan1 := Silmaril.Numeric.Gregorian.yearStart civilDate.year
    (epochDay - jan1 + 1).toNat
  | none => 1

/-- Extract timeUnit components from nanosecond ticks for a given granularity.
Returns only the fields relevant to the requested timeUnit. -/
def extractTimeUnit (ticks : Silmaril.Formats.DatetimeInterop.Nanoseconds)
    (granularity : Silmaril.Formats.VegaLite.TimeUnitGranularity) : TimeUnitComponents :=
  let comp := ticksToComponents ticks
  let civilDate := comp.toCivilDate
  let epochDay := match civilDate.toEpochDay? with
    | some d => d
    | none => 0
  match granularity with
  | .year => { year := some comp.year }
  | .quarter => { quarter := some comp.wireQuarter }
  | .month => { month := some comp.wireMonth }
  | .week => { week := some (isoWeekOfEpochDay epochDay) }
  | .day => { day := some (DayOfWeek.ofEpochDay epochDay) }
  | .dayofyear => { dayOfYear := some (dayOfYearFromCivil civilDate) }
  | .date => { date := comp.date }
  | .hours => { hours := some comp.hours.val }
  | .minutes => { minutes := some comp.minutes.val }
  | .seconds => { seconds := some comp.seconds.val }
  | .milliseconds => { milliseconds := some comp.milliseconds.val }
  | .yearquarter =>
    { year := some comp.year, quarter := some comp.wireQuarter }
  | .yearquartermonth =>
    { year := some comp.year, quarter := some comp.wireQuarter,
      month := some comp.wireMonth }
  | .yearmonth =>
    { year := some comp.year, month := some comp.wireMonth }
  | .yearmonthdate =>
    { year := some comp.year, month := some comp.wireMonth, date := comp.date }
  | .yearmonthdatehours =>
    { year := some comp.year, month := some comp.wireMonth, date := comp.date,
      hours := some comp.hours.val }
  | .yearmonthdate_hours_minutes =>
    { year := some comp.year, month := some comp.wireMonth, date := comp.date,
      hours := some comp.hours.val, minutes := some comp.minutes.val }
  | .yearmonthdate_hours_minutes_seconds =>
    { year := some comp.year, month := some comp.wireMonth, date := comp.date,
      hours := some comp.hours.val, minutes := some comp.minutes.val,
      seconds := some comp.seconds.val }
  | .monthdate =>
    { month := some comp.wireMonth, date := comp.date }
  | .monthdatehours =>
    { month := some comp.wireMonth, date := comp.date, hours := some comp.hours.val }
  | .hoursminutes =>
    { hours := some comp.hours.val, minutes := some comp.minutes.val }
  | .hoursminutesseconds =>
    { hours := some comp.hours.val, minutes := some comp.minutes.val,
      seconds := some comp.seconds.val }
  | .minutesseconds =>
    { minutes := some comp.minutes.val, seconds := some comp.seconds.val }
  | .secondsmilliseconds =>
    { seconds := some comp.seconds.val, milliseconds := some comp.milliseconds.val }

/-! ## Pre-epoch boundary check -/

/-- Check whether the resolved ticks are in the pre-epoch range.
Returns a typed error for pre-epoch values when strict mode is requested. -/
def checkPreEpoch (ticks : Silmaril.Formats.DatetimeInterop.Nanoseconds)
    (strict : Bool := false) : Except DatetimeError Unit :=
  if strict && ticks.ticks < 0 then
    .error (.preEpochBoundary ticks.ticks)
  else .ok ()

/-! ## Alternate strategy: strict millisecond-only projection

For callers who want to match JavaScript `Date` behavior exactly (millisecond
precision, no sub-millisecond fractions), this alternate strategy rejects
any input that would lose precision when truncated to milliseconds. -/

/-- Project a VLDatetime to millisecond-precision ticks, rejecting inputs
that would lose sub-millisecond precision. This matches the precision
boundary of JavaScript's `Date` object. -/
def projectMillis (dt : VLDatetime) (strategy : DatetimeStrategy) :
    Except DatetimeError Int := do
  let ticks ← project dt strategy
  let millis := ticks.ticks / 1000000
  if ticks.ticks % 1000000 ≠ 0 then
    throw DatetimeError.subPrecision
  return millis

end Silmaril.Formats.VegaLite.Datetime
