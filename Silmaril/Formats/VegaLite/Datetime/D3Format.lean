module

import Silmaril.Formats.VegaLite.Datetime.Defs
meta import Silmaril.Formats.VegaLite.Datetime.Defs

/-! # D3 time-format: pattern classification, numeric format and parse

Provides a concrete D3 time-format capability for the numeric directive
subset, using existing Gregorian and tick APIs.

## Supported (numeric) directives

| Directive | Width | Meaning | Range |
|-----------|-------|---------|-------|
| `%Y` | 4+ | Full year (0-padded to 4 digits) | any |
| `%m` | 2 | Month (01–12) | 1–12 |
| `%d` | 2 | Day of month (01–31) | 1–31 |
| `%H` | 2 | Hour, 24-hour (00–23) | 0–23 |
| `%M` | 2 | Minute (00–59) | 0–59 |
| `%S` | 2 | Second (00–59) | 0–59 |
| `%L` | 3 | Millisecond (000–999) | 0–999 |
| `%f` | 6 | Microsecond (000000–999999) | 0–999999 |
| `%%` | 1 | Literal `%` | — |

## Unsupported (locale-dependent) directives

These directives require locale data (month names, AM/PM, etc.)
supplied as `D3Locale`. When encountered without a locale input,
they produce typed `D3FormatError.localeRequired` errors identifying
the specific missing locale input.

| Directive | Requires | Locale field |
|-----------|----------|-------------|
| `%p` | AM/PM designator | `D3Locale.amDesignator` / `pmDesignator` |
| `%I` | 12-hour (needs AM/PM context) | `D3Locale.amDesignator` |
| `%B` | Full month name | `D3Locale.monthFull` |
| `%b` | Abbreviated month name | `D3Locale.monthAbbr` |
| `%A` | Full weekday name | not available (needs day-of-week) |
| `%a` | Abbreviated weekday name | not available (needs day-of-week) |
| `%Z` | Timezone offset string | explicit `offsetStr` parameter |

This module does not present partial D3 support as full.
`D3Pattern.isNumericOnly` lets callers check whether a pattern can
be fully formatted without locale data, and
`D3Pattern.unsupportedDirectives` lists exactly which locale inputs
are missing. -/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Datetime.D3Format

/-! ## Directive classification -/

/-- A numeric D3 time-format directive that can be formatted and parsed
    without locale data. Each directive has a fixed output width. -/
inductive D3Directive where
  | year4         -- %Y: 4+ digit year
  | month2        -- %m: 2-digit month (01–12)
  | day2          -- %d: 2-digit day (01–31)
  | hour24        -- %H: 2-digit 24-hour (00–23)
  | minute2       -- %M: 2-digit minute (00–59)
  | second2       -- %S: 2-digit second (00–59)
  | millisecond3  -- %L: 3-digit millisecond (000–999)
  | microsecond6  -- %f: 6-digit microsecond (000000–999999)
  deriving DecidableEq, Repr

/-- The minimum output/parse width of a numeric directive. -/
def D3Directive.width : D3Directive → Nat
  | .year4 => 4
  | .month2 | .day2 | .hour24 | .minute2 | .second2 => 2
  | .millisecond3 => 3
  | .microsecond6 => 6

/-- What locale input a locale-dependent directive requires. -/
inductive LocaleRequirement where
  | amPmDesignator        -- %p, %I: AM/PM or 12-hour format
  | monthName             -- %B, %b: full or abbreviated month name
  | weekdayName           -- %A, %a: full or abbreviated weekday name
  | timezoneOffsetString  -- %Z: timezone offset string
  deriving DecidableEq, Repr

/-- Classification of a `%`-directive character. -/
inductive D3DirectiveClass where
  | numeric (d : D3Directive)
  | locale (char : Char) (req : LocaleRequirement)
  | unknown (char : Char)
  deriving DecidableEq, Repr

/-- Classify a D3 directive character following `%`. -/
def classifyDirective (c : Char) : D3DirectiveClass :=
  match c with
  | 'Y' => .numeric .year4
  | 'm' => .numeric .month2
  | 'd' => .numeric .day2
  | 'H' => .numeric .hour24
  | 'M' => .numeric .minute2
  | 'S' => .numeric .second2
  | 'L' => .numeric .millisecond3
  | 'f' => .numeric .microsecond6
  | 'p' => .locale 'p' .amPmDesignator
  | 'I' => .locale 'I' .amPmDesignator
  | 'B' => .locale 'B' .monthName
  | 'b' => .locale 'b' .monthName
  | 'A' => .locale 'A' .weekdayName
  | 'a' => .locale 'a' .weekdayName
  | 'Z' => .locale 'Z' .timezoneOffsetString
  | c   => .unknown c

/-! ## Pattern elements -/

/-- A classified element of a D3 format pattern. -/
inductive D3PatternElement where
  | numeric (d : D3Directive)
  | literal (c : Char)
  | locale (char : Char) (req : LocaleRequirement)
  | unknown (char : Char)
  deriving DecidableEq, Repr

/-- A classified D3 format pattern. -/
abbrev D3Pattern := List D3PatternElement

/-- Parse a D3 format string into classified pattern elements. -/
def parseD3PatternChars : List Char → D3Pattern
  | [] => []
  | '%' :: rest =>
    match rest with
    | '%' :: rest' => .literal '%' :: parseD3PatternChars rest'
    | c :: rest' =>
      match classifyDirective c with
      | .numeric d => .numeric d :: parseD3PatternChars rest'
      | .locale ch req => .locale ch req :: parseD3PatternChars rest'
      | .unknown ch => .unknown ch :: parseD3PatternChars rest'
    | [] => [.unknown '%']
  | c :: rest => .literal c :: parseD3PatternChars rest

/-- Parse a D3 format string into classified pattern elements. -/
def parseD3Pattern (pattern : String) : D3Pattern :=
  parseD3PatternChars pattern.toList

/-- Whether all directives in a pattern are numeric (no locale/unknown). -/
def D3Pattern.isNumericOnly : D3Pattern → Bool
  | [] => true
  | .numeric _ :: rest => D3Pattern.isNumericOnly rest
  | .literal _ :: rest => D3Pattern.isNumericOnly rest
  | _ :: _ => false

/-- Collect all locale-dependent directives in a pattern with their requirements. -/
def D3Pattern.unsupportedDirectives : D3Pattern → List (Char × LocaleRequirement)
  | [] => []
  | .locale c req :: rest => (c, req) :: D3Pattern.unsupportedDirectives rest
  | _ :: rest => D3Pattern.unsupportedDirectives rest

/-- Collect all unknown directive characters in a pattern. -/
def D3Pattern.unknownDirectives : D3Pattern → List Char
  | [] => []
  | .unknown c :: rest => c :: D3Pattern.unknownDirectives rest
  | _ :: rest => D3Pattern.unknownDirectives rest

/-! ## Calendar/time fields for format and parse -/

/-- Decomposed calendar and time-of-day fields for D3 format/parse.
    All fields use natural numbering: month 1–12, day 1–31.
    Fields default to midnight 0001-01-01 for fields absent from a pattern. -/
structure D3Fields where
  year : Int := 1
  month : Nat := 1       -- 1–12
  day : Nat := 1         -- 1–31
  hour : Nat := 0        -- 0–23
  minute : Nat := 0      -- 0–59
  second : Nat := 0      -- 0–59
  millisecond : Nat := 0 -- 0–999 (millisecond-of-second, for %L)
  microsecond : Nat := 0 -- 0–999999 (microsecond-of-second, for %f)
  deriving DecidableEq, Repr

/-! ## Locale input contract -/

/-- Locale data for locale-dependent D3 directives.
    When supplied to `formatD3`, directives like `%B` (month name) and
    `%p` (AM/PM) are formatted; without it, they produce typed errors
    identifying which locale input is missing.

    Weekday names (`%A`, `%a`) are not supported even with locale data:
    they require a day-of-week computation not available in this module.
    Callers needing weekday formatting should compute it externally. -/
structure D3Locale where
  /-- Full month names, 0-indexed: `monthFull ⟨0, _⟩ = "January"`. -/
  monthFull : Fin 12 → String
  /-- Abbreviated month names, 0-indexed: `monthAbbr ⟨0, _⟩ = "Jan"`. -/
  monthAbbr : Fin 12 → String
  /-- AM designator (typically `"AM"`). -/
  amDesignator : String
  /-- PM designator (typically `"PM"`). -/
  pmDesignator : String

/-! ## Format errors -/

/-- Typed errors from D3 format operations.
    Each error identifies the specific directive and what input is missing. -/
inductive D3FormatError where
  /-- A locale-dependent directive was encountered without locale data,
      or the directive requires a locale input not modeled (weekday names). -/
  | localeRequired (directive : Char) (requirement : LocaleRequirement)
  /-- An unknown directive character was encountered. -/
  | unknownDirective (char : Char)
  /-- A field value is out of the directive's representable range. -/
  | outOfRange (directive : D3Directive) (value : Int) (minVal maxVal : Int)
  deriving DecidableEq, Repr

/-! ## Numeric formatter -/

/-- Zero-pad a natural number to the given width. -/
def zeroPad (n : Nat) (width : Nat) : String :=
  let s := toString n
  if s.length ≥ width then s
  else String.ofList (List.replicate (width - s.length) '0') ++ s

/-- Format a single numeric directive from D3 fields. -/
def formatNumericDirective (d : D3Directive) (fields : D3Fields) :
    Except D3FormatError String :=
  match d with
  | .year4 =>
    if fields.year < 0 then .ok ("-" ++ zeroPad fields.year.natAbs 4)
    else .ok (zeroPad fields.year.toNat 4)
  | .month2 =>
    if fields.month < 1 || fields.month > 12 then
      .error (.outOfRange .month2 fields.month 1 12)
    else .ok (zeroPad fields.month 2)
  | .day2 =>
    if fields.day < 1 || fields.day > 31 then
      .error (.outOfRange .day2 fields.day 1 31)
    else .ok (zeroPad fields.day 2)
  | .hour24 =>
    if fields.hour > 23 then
      .error (.outOfRange .hour24 fields.hour 0 23)
    else .ok (zeroPad fields.hour 2)
  | .minute2 =>
    if fields.minute > 59 then
      .error (.outOfRange .minute2 fields.minute 0 59)
    else .ok (zeroPad fields.minute 2)
  | .second2 =>
    if fields.second > 59 then
      .error (.outOfRange .second2 fields.second 0 59)
    else .ok (zeroPad fields.second 2)
  | .millisecond3 =>
    if fields.millisecond > 999 then
      .error (.outOfRange .millisecond3 fields.millisecond 0 999)
    else .ok (zeroPad fields.millisecond 3)
  | .microsecond6 =>
    if fields.microsecond > 999999 then
      .error (.outOfRange .microsecond6 fields.microsecond 0 999999)
    else .ok (zeroPad fields.microsecond 6)

/-- Format a locale-dependent directive (non-recursive helper). -/
def formatLocaleDirective (c : Char) (req : LocaleRequirement)
    (fields : D3Fields) (locale : Option D3Locale) (offsetStr : Option String) :
    Except D3FormatError String :=
  match req with
  | .monthName =>
    match locale with
    | none => .error (.localeRequired c req)
    | some loc =>
      if h : 1 ≤ fields.month ∧ fields.month ≤ 12 then
        .ok (match c with
          | 'B' => loc.monthFull ⟨fields.month - 1, by omega⟩
          | _   => loc.monthAbbr ⟨fields.month - 1, by omega⟩)
      else .error (.outOfRange .month2 fields.month 1 12)
  | .amPmDesignator =>
    match locale with
    | none => .error (.localeRequired c req)
    | some loc =>
      match c with
      | 'p' => .ok (if fields.hour ≥ 12 then loc.pmDesignator else loc.amDesignator)
      | _   => -- %I: 12-hour format
        let h12 := if fields.hour == 0 then 12
                   else if fields.hour > 12 then fields.hour - 12
                   else fields.hour
        .ok (zeroPad h12 2)
  | .weekdayName =>
    -- Weekday names require day-of-week computation from the Gregorian date,
    -- which is not available in this module. This is explicitly unsupported.
    .error (.localeRequired c .weekdayName)
  | .timezoneOffsetString =>
    match offsetStr with
    | some s => .ok s
    | none => .error (.localeRequired c req)

/-- Format a D3 pattern using decomposed fields.

    Numeric directives are formatted directly. Locale-dependent directives
    require a `D3Locale` input; without it, they produce typed errors
    identifying the missing input. The offset directive (`%Z`) requires
    an explicit `offsetStr` parameter. -/
def formatD3 (pattern : D3Pattern) (fields : D3Fields)
    (locale : Option D3Locale := none) (offsetStr : Option String := none) :
    Except D3FormatError String :=
  loop pattern ""
where
  loop : D3Pattern → String → Except D3FormatError String
  | [], acc => .ok acc
  | .numeric d :: rest, acc =>
    match formatNumericDirective d fields with
    | .ok s => loop rest (acc ++ s)
    | .error e => .error e
  | .literal c :: rest, acc =>
    loop rest (acc ++ String.ofList [c])
  | .locale c req :: rest, acc =>
    match formatLocaleDirective c req fields locale offsetStr with
    | .ok s => loop rest (acc ++ s)
    | .error e => .error e
  | .unknown c :: _, _ =>
    .error (.unknownDirective c)

/-- Convenience: format with a pattern string. -/
def formatD3Str (patternStr : String) (fields : D3Fields)
    (locale : Option D3Locale := none) (offsetStr : Option String := none) :
    Except D3FormatError String :=
  formatD3 (parseD3Pattern patternStr) fields locale offsetStr

/-! ## Parse errors -/

/-- Typed errors from D3 parse operations. -/
inductive D3ParseError where
  /-- Expected a digit, found this character. -/
  | expectedDigit (found : Char)
  /-- Input ended before the pattern was fully consumed. -/
  | unexpectedEnd
  /-- A literal character in the pattern did not match the input. -/
  | literalMismatch (expected found : Char)
  /-- A locale-dependent directive was encountered (cannot parse without locale). -/
  | localeDirective (char : Char) (requirement : LocaleRequirement)
  /-- An unknown directive was encountered. -/
  | unknownDirective (char : Char)
  /-- Input had trailing characters after the pattern was fully consumed. -/
  | trailingInput (remaining : Nat)
  deriving DecidableEq, Repr

/-! ## Numeric parser -/

/-- Consume exactly `width` decimal digits from the input. -/
def consumeDigits : Nat → List Char → Nat → Except D3ParseError (Nat × List Char)
  | 0, rest, acc => .ok (acc, rest)
  | _+1, [], _ => .error .unexpectedEnd
  | n+1, c :: rest, acc =>
    if c.isDigit then
      consumeDigits n rest (acc * 10 + (c.toNat - '0'.toNat))
    else
      .error (.expectedDigit c)

/-- Update a D3Fields with a parsed directive value. -/
def updateField (d : D3Directive) (val : Nat) (fields : D3Fields) : D3Fields :=
  match d with
  | .year4 => { fields with year := val }
  | .month2 => { fields with month := val }
  | .day2 => { fields with day := val }
  | .hour24 => { fields with hour := val }
  | .minute2 => { fields with minute := val }
  | .second2 => { fields with second := val }
  | .millisecond3 => { fields with millisecond := val }
  | .microsecond6 => { fields with microsecond := val }

/-- Parse an input string using a classified D3 pattern.
    Returns the parsed fields and remaining input characters.

    Numeric directives consume fixed-width digit fields.
    Literal characters must match exactly.
    Locale-dependent and unknown directives produce typed errors. -/
def parseD3Loop : D3Pattern → List Char → D3Fields →
    Except D3ParseError (D3Fields × List Char)
  | [], remaining, fields => .ok (fields, remaining)
  | .numeric d :: rest, chars, fields =>
    match consumeDigits d.width chars 0 with
    | .ok (val, remaining) => parseD3Loop rest remaining (updateField d val fields)
    | .error e => .error e
  | .literal expected :: rest, actual :: chars, fields =>
    if expected == actual then parseD3Loop rest chars fields
    else .error (.literalMismatch expected actual)
  | .literal _ :: _, [], _ => .error .unexpectedEnd
  | .locale c req :: _, _, _ => .error (.localeDirective c req)
  | .unknown c :: _, _, _ => .error (.unknownDirective c)

/-- Parse an input string using a D3 pattern into D3 fields.
    Rejects trailing input after the pattern is consumed. -/
def parseD3 (pattern : D3Pattern) (input : String) :
    Except D3ParseError D3Fields :=
  match parseD3Loop pattern input.toList {} with
  | .ok (fields, []) => .ok fields
  | .ok (_, remaining) => .error (.trailingInput remaining.length)
  | .error e => .error e

/-- Convenience: parse with a pattern string. -/
def parseD3Str (patternStr : String) (input : String) :
    Except D3ParseError D3Fields :=
  parseD3 (parseD3Pattern patternStr) input

/-! ## D3 format capability interface -/

/-- D3 time-format capability interface.

    This is a *real capability*, not a flags enum: it carries concrete
    pattern classification, format, and parse functions. The standard
    implementation (`D3FormatCap.standard`) provides the numeric
    directive subset; callers can supply alternative implementations
    (e.g. wrapping a d3-time-format runtime).

    The `classifyPattern` function lets callers audit a pattern before
    use: `D3Pattern.isNumericOnly` checks whether the standard
    implementation can handle it without locale data. -/
structure D3FormatCap where
  /-- Classify a D3 format string into typed elements. -/
  classifyPattern : String → D3Pattern
  /-- Format decomposed fields using a classified pattern.
      Locale-dependent directives require locale input. -/
  format : D3Pattern → D3Fields → Option D3Locale → Option String →
    Except D3FormatError String
  /-- Parse an input string using a classified pattern. -/
  parse : D3Pattern → String → Except D3ParseError D3Fields

/-- The standard numeric D3 format capability.

    Implements format/parse for `%Y %m %d %H %M %S %L %f %%`.
    With a `D3Locale`, also formats `%B %b %p %I %Z`.
    Weekday names (`%A %a`) are explicitly unsupported (need day-of-week).

    This does **not** present partial D3 support as full.
    Use `D3Pattern.isNumericOnly` and `D3Pattern.unsupportedDirectives`
    to audit patterns before formatting. -/
def D3FormatCap.standard : D3FormatCap where
  classifyPattern := parseD3Pattern
  format := fun pat fields loc off => formatD3 pat fields loc off
  parse := parseD3

end Silmaril.Formats.VegaLite.Datetime.D3Format

/-! ## Executable assertions -/

open Silmaril.Formats.VegaLite.Datetime.D3Format

/- Pattern classification -/
#guard parseD3Pattern "%Y-%m-%d" = [.numeric .year4, .literal '-', .numeric .month2, .literal '-', .numeric .day2]
#guard parseD3Pattern "%H:%M:%S" = [.numeric .hour24, .literal ':', .numeric .minute2, .literal ':', .numeric .second2]
#guard parseD3Pattern "%Y-%m-%dT%H:%M:%S.%L" =
  [.numeric .year4, .literal '-', .numeric .month2, .literal '-', .numeric .day2,
   .literal 'T', .numeric .hour24, .literal ':', .numeric .minute2, .literal ':',
   .numeric .second2, .literal '.', .numeric .millisecond3]
#guard parseD3Pattern "%%" = [.literal '%']
#guard parseD3Pattern "%" = [.unknown '%']
#guard parseD3Pattern "%B %d, %Y" = [.locale 'B' .monthName, .literal ' ', .numeric .day2, .literal ',', .literal ' ', .numeric .year4]

/- Numeric-only check -/
#guard (parseD3Pattern "%Y-%m-%d").isNumericOnly = true
#guard (parseD3Pattern "%B %d, %Y").isNumericOnly = false
#guard (parseD3Pattern "%H:%M:%S.%f").isNumericOnly = true

/- Unsupported directives -/
#guard (parseD3Pattern "%Y-%m-%d").unsupportedDirectives = []
#guard (parseD3Pattern "%B %p %Z").unsupportedDirectives =
  [('B', .monthName), ('p', .amPmDesignator), ('Z', .timezoneOffsetString)]

/- Numeric formatting -/
#guard formatD3Str "%Y-%m-%d" { year := 2025, month := 1, day := 15 } =
  .ok "2025-01-15"
#guard formatD3Str "%H:%M:%S" { year := 1, hour := 17, minute := 30, second := 45 } =
  .ok "17:30:45"
#guard formatD3Str "%Y-%m-%dT%H:%M:%S.%L"
    { year := 2025, month := 3, day := 9, hour := 7, minute := 0, second := 0, millisecond := 42 } =
  .ok "2025-03-09T07:00:00.042"
#guard formatD3Str "%Y" { year := 25 } = .ok "0025"
#guard formatD3Str "%Y" { year := -500 } = .ok "-0500"
#guard formatD3Str "%%" {} = .ok "%"
#guard formatD3Str "%f" { year := 1, microsecond := 42 } = .ok "000042"

/- Locale-dependent formatting without locale → typed error -/
#guard (formatD3Str "%B %d, %Y" { year := 2025, month := 3, day := 9 }).isOk = false
-- The error identifies the directive and requirement:
#guard formatD3Str "%B %d, %Y" { year := 2025, month := 3, day := 9 } =
  .error (.localeRequired 'B' .monthName)

/- Locale-dependent formatting with locale -/
private def testLocale : D3Locale where
  monthFull := fun
    | ⟨0, _⟩ => "January" | ⟨1, _⟩ => "February" | ⟨2, _⟩ => "March"
    | ⟨3, _⟩ => "April" | ⟨4, _⟩ => "May" | ⟨5, _⟩ => "June"
    | ⟨6, _⟩ => "July" | ⟨7, _⟩ => "August" | ⟨8, _⟩ => "September"
    | ⟨9, _⟩ => "October" | ⟨10, _⟩ => "November" | ⟨11, _⟩ => "December"
  monthAbbr := fun
    | ⟨0, _⟩ => "Jan" | ⟨1, _⟩ => "Feb" | ⟨2, _⟩ => "Mar"
    | ⟨3, _⟩ => "Apr" | ⟨4, _⟩ => "May" | ⟨5, _⟩ => "Jun"
    | ⟨6, _⟩ => "Jul" | ⟨7, _⟩ => "Aug" | ⟨8, _⟩ => "Sep"
    | ⟨9, _⟩ => "Oct" | ⟨10, _⟩ => "Nov" | ⟨11, _⟩ => "Dec"
  amDesignator := "AM"
  pmDesignator := "PM"

#guard formatD3Str "%B %d, %Y" { year := 2025, month := 3, day := 9 }
    (locale := some testLocale) = .ok "March 09, 2025"
#guard formatD3Str "%b %d" { year := 1, month := 1, day := 1 }
    (locale := some testLocale) = .ok "Jan 01"
#guard formatD3Str "%p" { year := 1, hour := 14 }
    (locale := some testLocale) = .ok "PM"
#guard formatD3Str "%p" { year := 1, hour := 9 }
    (locale := some testLocale) = .ok "AM"
#guard formatD3Str "%I" { year := 1, hour := 14 }
    (locale := some testLocale) = .ok "02"
#guard formatD3Str "%I" { year := 1, hour := 0 }
    (locale := some testLocale) = .ok "12"

/- Offset directive with explicit offset string -/
#guard formatD3Str "%H:%M %Z" { year := 1, hour := 17, minute := 30 }
    (offsetStr := some "+0530") = .ok "17:30 +0530"
#guard (formatD3Str "%Z" {} ).isOk = false

/- Out-of-range errors -/
#guard formatD3Str "%m" { year := 1, month := 13 } =
  .error (.outOfRange .month2 13 1 12)
#guard formatD3Str "%d" { year := 1, day := 0 } =
  .error (.outOfRange .day2 0 1 31)

/- Numeric parsing -/
#guard parseD3Str "%Y-%m-%d" "2025-01-15" =
  .ok { year := 2025, month := 1, day := 15 }
#guard parseD3Str "%H:%M:%S" "17:30:45" =
  .ok { year := 1, hour := 17, minute := 30, second := 45 }
#guard parseD3Str "%Y-%m-%dT%H:%M:%S.%L" "2025-03-09T07:00:00.042" =
  .ok { year := 2025, month := 3, day := 9, hour := 7, millisecond := 42 }

/- Parse errors: typed -/
#guard (parseD3Str "%Y-%m-%d" "2025/01/15").isOk = false
#guard parseD3Str "%Y-%m-%d" "2025/01/15" =
  .error (.literalMismatch '-' '/')
#guard (parseD3Str "%Y" "20").isOk = false
#guard parseD3Str "%Y-%m-%d" "2025-01-15extra" =
  .error (.trailingInput 5)

/- Locale parse directive → typed error -/
#guard parseD3Str "%B %d, %Y" "March 09, 2025" =
  .error (.localeDirective 'B' .monthName)

/- Round-trip: format then parse -/
private def roundTrip (_pat fields : D3Fields) : Bool :=
  match formatD3Str "%Y-%m-%dT%H:%M:%S" fields with
  | .ok s =>
    match parseD3Str "%Y-%m-%dT%H:%M:%S" s with
    | .ok fields' => fields' == fields
    | .error _ => false
  | .error _ => false

#guard roundTrip {} { year := 2025, month := 3, day := 9, hour := 7, minute := 0, second := 0 }
#guard roundTrip {} { year := 1970, month := 1, day := 1, hour := 0, minute := 0, second := 0 }
