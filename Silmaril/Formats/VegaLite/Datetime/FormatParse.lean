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

/-! # Vega-Lite `data.format.parse` datetime path (v5.21.0 pinned)

Implements a typed, parameterized interpretation of VL v5.21.0
`data.format.parse` temporal directives on input cells/rows, reusing
the existing `TemporalCap`, `D3FormatCap`, and projection infrastructure.

Uses `DataFormatParseConfig` and `TemporalParseMode` from
`Datetime/Defs.lean` — no duplicate type definitions.

## Pinned VL v5.21.0 wire syntax (from Vega v5.30.0 loader)

The VL spec `data.format.parse` maps field names to parse type strings.
The Vega loader (`packages/vega-loader/src/read.js`) recognizes:

- **`"date"`**: bare local-time parse → `toDate(input)` → `Date.parse(input)`
- **`"date:PATTERN"`**: D3 `timeParse(PATTERN)(input)`, local interpretation
- **`"utc:PATTERN"`**: D3 `utcParse(PATTERN)(input)`, UTC interpretation

**Bare `"utc"` is NOT valid VL wire syntax.** The Vega loader's
`typeParsers` does not include a `"utc"` key; the loader throws on bare
`"utc"` directives. The `TemporalParseMode.utc` mode is available for
programmatic use but cannot be constructed from a bare `"utc"` wire
directive through `parseDirective`.

**Pattern quoting**: `read.js` strips matching outer single or double
quotes from patterns (`"date:'%Y-%m-%d'"` → pattern `%Y-%m-%d`) and
splits mode from pattern on the first colon (clock-pattern colons like
`%H:%M:%S` are preserved).

## Modeling policies

This formalization models a subset of the Vega loader's datetime
parsing. The following are explicit **modeling policies**, not claims
of exact equivalence with the JavaScript runtime:

1. **Patternless parse (bare `"date"`)**: modeled as RFC 3339 parsing
   via the existing `projectText` path. The JS runtime uses
   `Date.parse(string)`, which accepts a broader range of date formats
   (e.g. `"Jan 15, 2025"`). Inputs outside the RFC 3339 subset produce
   typed `textParseError` errors.  Both `.date` and `.utc` modes
   delegate identically to `projectText` in this formalization.
   Note: bare `"utc"` is not valid VL wire syntax (the loader throws);
   the internal `.utc` mode without a pattern is a programmatic
   convenience, not `Date.UTC` parity — it does not model the JS
   `Date.UTC` constructor or Vega's UTC interpretation of local dates.

2. **Date-only ISO strings**: both `Date.parse` (ES2015+) and our
   `projectText` treat date-only ISO strings (e.g. `"2025-01-15"`) as
   UTC. Offset-less datetime strings (e.g. `"2025-01-15T12:00:00"`)
   are runtime-local in JS but treated as RFC 3339 input in our model.
   This is a known modeling gap.

3. **Number cells**: the Vega `defaultParser` for the `"date"` type
   returns numbers unchanged (they pass through as-is, not through
   `new Date(n)`).  The `toDate` utility does construct `new Date(n)`
   for number inputs, but that path is used by signal/expression code,
   not by `data.format.parse` column parsing.  This module rejects
   non-string cells with `notAString`.  Number-to-Date coercion is
   outside the current scope.
   See: `packages/vega-loader/src/read.js` (`typeParsers.date`),
   `packages/vega-util/src/toDate.js`.

4. **D3 parse capability**: patterned D3 parsing uses the `D3FormatCap`
   from `TemporalCap.d3Format`, not a hardcoded implementation. If the
   cap has no D3 capability (`d3Format = none`), patterned directives
   produce typed `noD3Capability` errors.

5. **Sub-millisecond precision**: `DatetimeComponents.milliseconds`
   limits precision to milliseconds (`Fin 1000`). The D3 `%f` directive
   (microseconds) is truncated to milliseconds (`microsecond / 1000`),
   matching JavaScript `Date`'s millisecond precision. Sub-ms digits
   are silently lost. If both `%L` (ms) and `%f` (μs) are populated
   (unusual), the microsecond value takes precedence when nonzero.

6. **D3 field bounds**: D3 parsed fields are bounds-checked when
   converting to `DatetimeComponents`. The standard D3 parser produces
   in-range values, but an injected `D3FormatCap` could produce
   arbitrary values. Out-of-range fields produce typed
   `fieldBoundsError` errors, not silently normalized via modulo.

7. **Null and empty**: null cells and empty strings are preserved as
   `none` in the output.  For patternless mode this matches `toDate`
   behavior (`toDate(null)` and `toDate("")` both return `null`).
   For patterned mode, the Vega loader passes input directly to D3
   `timeParse`/`utcParse` (bypassing `toDate`); D3 returns `null` for
   empty strings.  Null/empty preservation is a modeling policy applied
   uniformly across both modes.

## Scope and boundaries

This module covers the **numeric D3 directive subset** (`%Y %m %d %H
%M %S %L %f`), which is what `D3FormatCap.standard` supports. For
this subset, parsing is fully executable and projectable.

Locale-dependent directives (`%B %b %p %I %A %a`) require a
`D3Locale` input that this module does not assume — they produce typed
`D3ParseError.localeDirective` errors identifying the missing input.

**D3 fields are wall components only.** The `D3Fields` structure
returned by `D3FormatCap.parse` represents calendar wall-clock
components (year, month, day, hours, minutes, seconds, milliseconds).
There are no timezone offset (`%Z`, `%z`) or instant directives in the
supported subset.  Timezone interpretation is deferred to the
`TemporalCap` projection stage (`projectComponentsWithCap`), which
applies the cap's timezone model.  This separation holds unless the
`D3FormatCap` capability contract evolves to include offset-aware
directives.

## Pinned Vega loader references

- `packages/vega-loader/src/read.js`: `typeParsers`, first-colon split, quote stripping
- `packages/vega-loader/src/type.js`: type inference (`date` from ISO-like strings)
- `packages/vega-util/src/toDate.js`: null/empty → null, number → Date(n), string → Date.parse
- Patterned D3: `d3-time-format` `timeParse`/`utcParse`, bypasses `toDate`
-/

@[expose] public section

namespace Silmaril.Formats.VegaLite.Datetime.FormatParse

open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.VegaLite.Datetime.D3Format
open Silmaril.Formats.VegaLite.Data (CellValue)
open Silmaril.Formats.DatetimeInterop (Nanoseconds)

/-! ## Directive parsing errors -/

/-- Errors from parsing a VL `format.parse` directive string into a
`DataFormatParseConfig`. These are wire-syntax errors, not cell-parse errors. -/
inductive DirectiveParseError where
  /-- Bare `"utc"` is not valid VL wire syntax. The Vega loader's
      `typeParsers` does not include `"utc"` as a key; it throws.
      Use `"utc:PATTERN"` or construct `DataFormatParseConfig` directly
      for programmatic UTC-no-pattern use. -/
  | bareUtcNotSupported
  /-- A colon-separated directive has an empty pattern after quote
      stripping (e.g. `"date:"`, `"utc:''"`). -/
  | emptyPattern (directive : String)
  deriving DecidableEq, Repr

/-! ## D3 field bounds errors -/

/-- Bounds errors from converting D3 parsed fields to DatetimeComponents.
Fields from an injected `D3FormatCap` are not assumed to be in range;
out-of-range values produce these errors, not silent modulo normalization. -/
inductive D3FieldBoundsError where
  | monthOutOfRange (value : Nat)       -- must be 1..12
  | dayOutOfRange (value : Nat)         -- must be 1..31
  | hourOutOfRange (value : Nat)        -- must be 0..23
  | minuteOutOfRange (value : Nat)      -- must be 0..59
  | secondOutOfRange (value : Nat)      -- must be 0..59
  | millisecondOutOfRange (value : Nat) -- must be 0..999
  deriving DecidableEq, Repr

/-! ## Cell parse errors -/

/-- Typed errors from parsing a temporal cell value.
Each error identifies the field, the input, and the specific failure. -/
inductive CellParseError where
  /-- The D3 pattern parse failed with a typed error. -/
  | d3ParseError (field : String) (input : String) (error : D3ParseError)
  /-- RFC 3339 / ISO 8601 parsing failed (for patternless `"date"`).
      **Modeling policy**: this covers the RFC 3339 subset of what JS
      `Date.parse` accepts. Non-ISO inputs produce this error. -/
  | textParseError (field : String) (input : String) (error : DatetimeError)
  /-- Datetime projection failed (invalid date, DST gap, etc.). -/
  | projectionError (field : String) (input : String) (error : DatetimeError)
  /-- D3 field values from the injected cap are out of `DatetimeComponents`
      bounds (e.g. month > 12, hour > 23). The standard D3 parser always
      produces in-range values; this guards against injected capabilities. -/
  | fieldBoundsError (field : String) (input : String) (error : D3FieldBoundsError)
  /-- A D3 pattern was requested but `TemporalCap.d3Format = none`:
      the capability has no D3 parse executor. -/
  | noD3Capability (field : String)
  /-- The input cell is not a string (expected string for temporal parsing).
      **Modeling policy**: the VL `toDate(number)` coerces numbers to epoch-ms
      Dates; this module rejects them. See modeling policies in module doc. -/
  | notAString (field : String) (rowIdx : Nat)
  deriving DecidableEq, Repr

/-! ## Pattern quoting and directive parsing

Wire the VL v5.21.0 directive syntax into the existing
`DataFormatParseConfig` representation from `Datetime/Defs.lean`. -/

/-- Strip matching outer quotes from a D3 pattern string.

Models VL v5.30.0 `read.js` behavior: if the pattern starts and ends
with the same quote character (single `'` or double `"`), those outer
quotes are removed. The inner content is returned. -/
def stripPatternQuotes (s : String) : String :=
  let cs := s.toList
  if h : cs.length ≥ 2 then
    let q := cs.get ⟨0, by omega⟩
    let qlast := cs.get ⟨cs.length - 1, by omega⟩
    if (q == '\'' || q == '"') && q == qlast then
      String.ofList (cs.take (cs.length - 1) |>.drop 1)
    else s
  else s

/-- Split a string at the first colon. Returns `none` if no colon is found.
Clock-pattern colons (e.g. `%H:%M:%S`) appear after the first colon and
are preserved in the second component. -/
def splitAtFirstColon (s : String) : Option (String × String) :=
  go s.toList []
where
  go : List Char → List Char → Option (String × String)
  | [], _ => none
  | ':' :: rest, acc => some (String.ofList acc.reverse, String.ofList rest)
  | c :: rest, acc => go rest (c :: acc)

/-- Parse a VL `format.parse` directive string into a `DataFormatParseConfig`.

**Recognized VL v5.21.0 wire forms:**
- `"date"` → `{ mode := .date }` (local, no pattern)
- `"date:PATTERN"` → `{ mode := .date, pattern := some PATTERN }` (strip outer quotes)
- `"utc:PATTERN"` → `{ mode := .utc, pattern := some PATTERN }` (strip outer quotes)

**Rejected forms:**
- `"utc"` (bare) → `DirectiveParseError.bareUtcNotSupported`
- `"date:"`, `"utc:''"` → `DirectiveParseError.emptyPattern`

**Non-temporal directives** (e.g. `"number"`, `"boolean"`, `"string"`)
return `.ok none` — they are not parse errors, just not temporal.

Pattern splitting uses the **first colon**, preserving clock colons. -/
def parseDirective (directive : String) :
    Except DirectiveParseError (Option DataFormatParseConfig) :=
  if directive == "date" then
    .ok (some { mode := .date })
  else if directive == "utc" then
    .error .bareUtcNotSupported
  else
    match splitAtFirstColon directive with
    | some (pfx, rawPattern) =>
      let pat := stripPatternQuotes rawPattern
      if pat.isEmpty then
        .error (.emptyPattern directive)
      else
        match pfx with
        | "date" => .ok (some { mode := .date, pattern := some pat })
        | "utc" => .ok (some { mode := .utc, pattern := some pat })
        | _ => .ok none  -- not a temporal prefix
    | none => .ok none  -- no colon, not "date" or "utc" → non-temporal

/-! ## D3Fields → DatetimeComponents bridge

Convert parsed D3 fields (natural numbering, month 1–12) to VL
DatetimeComponents (0-indexed month, January = 0) with explicit
bounds checking. -/

/-- Convert D3 parsed fields to a `DatetimeComponents` with checked bounds.

D3Fields uses natural numbering (month 1–12); DatetimeComponents uses
0-indexed months (January = 0). The UTC flag is derived from the
`TemporalParseMode` (`.date` → local, `.utc` → UTC).

**Bounds checking:** each field is checked against the
`DatetimeComponents` constraints. Invalid fields produce typed errors,
never modulo-normalized. The standard `D3FormatCap.standard` parser
always produces in-range values for well-formed input; these checks
guard against injected capabilities.

**Sub-millisecond precision policy:** when the D3 `%f` directive
parsed a microsecond value, it is truncated to milliseconds
(`microsecond / 1000`), matching JavaScript `Date`'s ms precision.
If both `%L` (ms) and `%f` (μs) are populated (unusual), the
microsecond value takes precedence when nonzero. -/
def d3FieldsToComponents (fields : D3Fields) (mode : TemporalParseMode) :
    Except D3FieldBoundsError DatetimeComponents :=
  if _ : fields.month < 1 then .error (.monthOutOfRange fields.month)
  else if _ : fields.month > 12 then .error (.monthOutOfRange fields.month)
  else if _ : fields.day < 1 then .error (.dayOutOfRange fields.day)
  else if _ : fields.day > 31 then .error (.dayOutOfRange fields.day)
  else if _ : fields.hour > 23 then .error (.hourOutOfRange fields.hour)
  else if _ : fields.minute > 59 then .error (.minuteOutOfRange fields.minute)
  else if _ : fields.second > 59 then .error (.secondOutOfRange fields.second)
  else
    -- Sub-ms policy: %f (microsecond) takes precedence when nonzero
    let ms := if fields.microsecond > 0 then fields.microsecond / 1000
              else fields.millisecond
    if _ : ms > 999 then .error (.millisecondOutOfRange ms)
    else
      .ok { year := fields.year
            month := ⟨fields.month - 1, by omega⟩
            date := some fields.day
            hours := ⟨fields.hour, by omega⟩
            minutes := ⟨fields.minute, by omega⟩
            seconds := ⟨fields.second, by omega⟩
            milliseconds := ⟨ms, by omega⟩
            utc := match mode with | .utc => true | .date => false }

/-! ## Cell parsing

The core function: parse a string cell value as a temporal value
using a `DataFormatParseConfig` and `TemporalCap`.

**D3 capability is parametric**: patterned parsing uses `cap.d3Format`,
not the hardcoded `D3FormatCap.standard`. This lets callers inject a
custom D3 implementation (e.g. wrapping a d3-time-format runtime).
If the cap has no D3 capability, patterned directives produce
typed `noD3Capability` errors. -/

/-- Parse a string cell as a temporal datetime, returning nanosecond ticks.

For cells with a D3 pattern:
1. Obtain the D3 capability from `cap.d3Format` (error if `none`)
2. Classify the pattern via the cap's `classifyPattern`
3. Parse the input string using the cap's `parse`
4. Convert D3Fields → DatetimeComponents with checked bounds
5. Project through `projectComponentsWithCap` using the capability

For cells without a pattern (bare `"date"` mode):
Delegates to `projectText` (RFC 3339 parsing). **Modeling policy:**
both `.date` and `.utc` modes produce the same result through this
path — the distinction matters in JS (`Date.parse` vs `Date.UTC`) but
our formalization treats RFC 3339 offsets as authoritative in both. -/
def parseTemporalCell (field : String) (input : String)
    (spec : DataFormatParseConfig) (cap : TemporalCap) :
    Except CellParseError Nanoseconds :=
  match spec.pattern with
  | some pat =>
    -- D3 pattern path: use the cap's D3 capability (not hardcoded standard)
    match cap.d3Format with
    | none => .error (.noD3Capability field)
    | some d3cap =>
      let classified := d3cap.classifyPattern pat
      match d3cap.parse classified input with
      | .error e => .error (.d3ParseError field input e)
      | .ok fields =>
        match d3FieldsToComponents fields spec.mode with
        | .error e => .error (.fieldBoundsError field input e)
        | .ok dt =>
          match projectComponentsWithCap dt cap with
          | .error e => .error (.projectionError field input e)
          | .ok ns => .ok ns
  | none =>
    -- No pattern: RFC 3339 / text parsing via projectText.
    -- Modeling policy: both .date and .utc modes delegate identically to
    -- projectText here. The JS runtime uses Date.parse which has broader
    -- acceptance and distinguishes local vs UTC interpretation; our model
    -- covers the RFC 3339 subset only.
    match projectText input with
    | .error e => .error (.textParseError field input e)
    | .ok proj => .ok proj.ticks

/-- Parse a nullable string cell: `none` and empty strings are preserved
    as `none`; non-empty strings are parsed.

    **Modeling policy:** matches VL `toDate` behavior where
    `toDate(null)` and `toDate("")` both return `null`. -/
def parseTemporalCell? (field : String) (input : Option String)
    (spec : DataFormatParseConfig) (cap : TemporalCap) :
    Except CellParseError (Option Nanoseconds) :=
  match input with
  | none => .ok none
  | some "" => .ok none
  | some s => (parseTemporalCell field s spec cap).map some

/-! ## Row parsing

Parse all temporal fields in a data row according to a field parse map. -/

/-- A field parse map: maps field names to their temporal parse config.
Uses `DataFormatParseConfig` from `Datetime/Defs.lean`. -/
abbrev FieldParseMap := List (String × DataFormatParseConfig)

/-- A parsed temporal row: maps field names to parsed nanosecond ticks
    or null. Non-temporal fields are excluded. -/
abbrev ParsedTemporalRow := List (String × Option Nanoseconds)

/-- Parse all temporal fields in an inline data row.

For each field in the parse map:
1. Look up the field in the row
2. If the cell is a string, parse it via `parseTemporalCell?`
3. If the cell is null, preserve as `none`
4. If the cell is not a string, produce `CellParseError.notAString`

**Modeling policy:** number cells are rejected with `.notAString`.
In the VL runtime, `toDate(number)` constructs `new Date(number)` from
epoch milliseconds. See modeling policies in module doc.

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

For both modes without a D3 pattern, `parseTemporalCell` delegates
identically to `projectText`. This is by construction: the no-pattern
branch does not inspect `spec.mode`. -/

/-- No-pattern cell parsing agrees with `projectText` for all modes.
    **Modeling policy note**: both `.date` and `.utc` produce the same
    result through `projectText`. The JS runtime distinguishes them
    (`Date.parse` vs `Date.UTC`) but our model does not. -/
theorem parseTemporalCell_noPattern (field input : String)
    (mode : TemporalParseMode) (cap : TemporalCap) :
    parseTemporalCell field input { mode := mode } cap =
    match projectText input with
    | .ok proj => .ok proj.ticks
    | .error e => .error (.textParseError field input e) := by
  unfold parseTemporalCell
  simp only
  cases projectText input <;> rfl

/-- UTC/no-pattern specialization (matches pinned `utc:` semantics for the
    RFC 3339 subset, without a D3 pattern). -/
theorem parseTemporalCell_utc_noPattern (field input : String) (cap : TemporalCap) :
    parseTemporalCell field input { mode := .utc } cap =
    match projectText input with
    | .ok proj => .ok proj.ticks
    | .error e => .error (.textParseError field input e) :=
  parseTemporalCell_noPattern field input .utc cap

/-- Date/no-pattern specialization (bare `"date"` directive path). -/
theorem parseTemporalCell_date_noPattern (field input : String) (cap : TemporalCap) :
    parseTemporalCell field input { mode := .date } cap =
    match projectText input with
    | .ok proj => .ok proj.ticks
    | .error e => .error (.textParseError field input e) :=
  parseTemporalCell_noPattern field input .date cap

/-- Empty string is always null regardless of spec or cap. -/
theorem parseTemporalCell?_empty (field : String)
    (spec : DataFormatParseConfig) (cap : TemporalCap) :
    parseTemporalCell? field (some "") spec cap = .ok none := by
  simp [parseTemporalCell?]

/-- None input is always null. -/
theorem parseTemporalCell?_none (field : String)
    (spec : DataFormatParseConfig) (cap : TemporalCap) :
    parseTemporalCell? field none spec cap = .ok none := by
  simp [parseTemporalCell?]

end Silmaril.Formats.VegaLite.Datetime.FormatParse

/-! ## Executable assertions

End-to-end fixtures exercising the `data.format.parse` datetime path.
See modeling policies in the module doc. -/

open Silmaril.Formats.VegaLite.Datetime.FormatParse
open Silmaril.Formats.VegaLite.Datetime
open Silmaril.Formats.VegaLite.Datetime.D3Format
open Silmaril.Formats.VegaLite.Data (CellValue)
open Silmaril.Numeric.TimeZone
open Silmaril.Numeric.TimeZone.Iana2025b

/-! ### Directive parsing (wire syntax) -/

-- date bare → valid VL wire syntax
#guard parseDirective "date" = .ok (some { mode := .date })
-- date:pattern → local with D3 pattern
#guard parseDirective "date:%Y-%m-%d" =
  .ok (some { mode := .date, pattern := some "%Y-%m-%d" })
-- utc:pattern → UTC with D3 pattern
#guard parseDirective "utc:%Y-%m-%dT%H:%M:%S" =
  .ok (some { mode := .utc, pattern := some "%Y-%m-%dT%H:%M:%S" })
-- bare utc → NOT valid VL wire syntax (loader throws)
#guard (parseDirective "utc").isOk = false
#guard parseDirective "utc" = .error .bareUtcNotSupported
-- empty pattern after colon → error
#guard parseDirective "date:" = .error (.emptyPattern "date:")
#guard parseDirective "utc:" = .error (.emptyPattern "utc:")
-- non-temporal directives → none (not an error, just not temporal)
#guard parseDirective "number" = .ok none
#guard parseDirective "boolean" = .ok none
#guard parseDirective "string" = .ok none

/-! ### Clock colons in patterns (first-colon split) -/

-- Clock-pattern colons preserved: split on FIRST colon only
#guard parseDirective "date:%H:%M:%S" =
  .ok (some { mode := .date, pattern := some "%H:%M:%S" })
#guard parseDirective "utc:%Y-%m-%dT%H:%M:%S.%L" =
  .ok (some { mode := .utc, pattern := some "%Y-%m-%dT%H:%M:%S.%L" })

/-! ### Pattern quote stripping -/

-- Matching single quotes stripped
#guard parseDirective "date:'%Y-%m-%d'" =
  .ok (some { mode := .date, pattern := some "%Y-%m-%d" })
-- Matching double quotes stripped
#guard parseDirective "utc:\"%H:%M:%S\"" =
  .ok (some { mode := .utc, pattern := some "%H:%M:%S" })
-- Mismatched quotes: NOT stripped
#guard parseDirective "date:'%Y-%m-%d\"" =
  .ok (some { mode := .date, pattern := some "'%Y-%m-%d\"" })
-- Quoted empty → empty after strip → error
#guard parseDirective "date:''" = .error (.emptyPattern "date:''")

/-! ### D3Fields → DatetimeComponents conversion (checked bounds) -/

-- Valid conversion
#guard (d3FieldsToComponents { year := 2025, month := 1, day := 15 } .utc).isOk = true
-- UTC mode → utc = true
#guard (d3FieldsToComponents { year := 2025, month := 1, day := 15 } .utc |>.map (·.utc)) =
  .ok true
-- Date mode → utc = false
#guard (d3FieldsToComponents { year := 2025, month := 1, day := 15 } .date |>.map (·.utc)) =
  .ok false
-- Month: D3 month 3 (March) → component month index 2
#guard (d3FieldsToComponents { year := 2025, month := 3, day := 9 } .utc |>.map (·.month.val)) =
  .ok 2

/-! Bounds errors — no modulo normalization -/

-- Month out of range: 0 (D3 uses 1-based months)
#guard d3FieldsToComponents { year := 2025, month := 0, day := 15 } .utc =
  .error (.monthOutOfRange 0)
-- Month out of range: 13
#guard d3FieldsToComponents { year := 2025, month := 13, day := 15 } .utc =
  .error (.monthOutOfRange 13)
-- Day out of range: 0
#guard d3FieldsToComponents { year := 2025, month := 1, day := 0 } .utc =
  .error (.dayOutOfRange 0)
-- Hour out of range: 24
#guard d3FieldsToComponents { year := 2025, month := 1, day := 15, hour := 24 } .utc =
  .error (.hourOutOfRange 24)
-- Minute out of range: 60
#guard d3FieldsToComponents { year := 2025, month := 1, day := 15, minute := 60 } .utc =
  .error (.minuteOutOfRange 60)
-- Second out of range: 60
#guard d3FieldsToComponents { year := 2025, month := 1, day := 15, second := 60 } .utc =
  .error (.secondOutOfRange 60)

/-! ### End-to-end: D3 pattern parse → projection (UTC)

Parse "2025-01-15" with `%Y-%m-%d` under UTC interpretation,
project through UTC capability → epoch nanoseconds for 2025-01-15T00:00:00Z.

2025-01-15 is epoch day 20103.
UTC nanos = 20103 × 86400 × 10⁹ = 1736899200000000000. -/

#guard (parseTemporalCell "date" "2025-01-15"
    { mode := .utc, pattern := some "%Y-%m-%d" }
    .utcMillis) =
  .ok ⟨1736899200000000000⟩

/-! ### End-to-end: D3 pattern parse → projection (UTC, with time)

Parse "2025-01-15T12:30:00" with `%Y-%m-%dT%H:%M:%S` under UTC.
UTC nanos = (20103 × 86400 + 12 × 3600 + 30 × 60) × 10⁹ = 1736944200000000000. -/

#guard (parseTemporalCell "ts" "2025-01-15T12:30:00"
    { mode := .utc, pattern := some "%Y-%m-%dT%H:%M:%S" }
    .utcMillis) =
  .ok ⟨1736944200000000000⟩

/-! ### End-to-end: D3 pattern parse → fixed-offset projection

Parse "2025-01-15T12:30:00" under local (`.date`) interpretation with
fixed offset +05:30 (330 minutes). -/

#guard (parseTemporalCell "ts" "2025-01-15T12:30:00"
    { mode := .date, pattern := some "%Y-%m-%dT%H:%M:%S" }
    (TemporalCap.fixedOffsetMillis 330)) =
  .ok ⟨1736944200000000000 - 330 * 60000000000⟩

/-! ### Named-zone DST: gap produces typed error

March 9, 2025, 02:30 EST → spring-forward gap (02:00–03:00 skipped).
Epoch day 2025-03-09 = 20156. -/

private def nyEarliest : TemporalCap :=
  TemporalCap.ofNamedZone newYork2025 .earliest

#guard (parseTemporalCell "ts" "2025-03-09T02:30:00"
    { mode := .date, pattern := some "%Y-%m-%dT%H:%M:%S" }
    nyEarliest).isOk = false

/-! ### Named-zone DST: fold with policy

November 2, 2025, 01:00 local → fall-back fold (EDT→EST).
Earliest picks EDT preimage: UTC = 1762059600 × 10⁹.
Latest picks EST preimage: UTC = 1762063200 × 10⁹. -/

#guard (parseTemporalCell "ts" "2025-11-02T01:00:00"
    { mode := .date, pattern := some "%Y-%m-%dT%H:%M:%S" }
    nyEarliest) =
  .ok ⟨1762059600000000000⟩

private def nyLatest : TemporalCap :=
  TemporalCap.ofNamedZone newYork2025 .latest

#guard (parseTemporalCell "ts" "2025-11-02T01:00:00"
    { mode := .date, pattern := some "%Y-%m-%dT%H:%M:%S" }
    nyLatest) =
  .ok ⟨1762063200000000000⟩

/-! ### Normal named-zone resolution

Mid-January 2025 EST. Local 12:00 → UTC 17:00.
Result nanos = 1736960400 × 10⁹. -/

#guard (parseTemporalCell "ts" "2025-01-15T12:00:00"
    { mode := .date, pattern := some "%Y-%m-%dT%H:%M:%S" }
    nyEarliest) =
  .ok ⟨1736960400000000000⟩

/-! ### Invalid input: D3 parse error (typed) -/

#guard parseTemporalCell "d" "2025/01/15"
    { mode := .utc, pattern := some "%Y-%m-%d" }
    .utcMillis =
  .error (.d3ParseError "d" "2025/01/15" (.literalMismatch '-' '/'))

/-! ### Invalid input: locale-dependent directive (typed) -/

#guard parseTemporalCell "d" "March 15, 2025"
    { mode := .utc, pattern := some "%B %d, %Y" }
    .utcMillis =
  .error (.d3ParseError "d" "March 15, 2025" (.localeDirective 'B' .monthName))

/-! ### Null and missing preservation (modeling policy: matches VL toDate) -/

#guard parseTemporalCell? "d" none
    { mode := .utc } .utcMillis = .ok none

#guard parseTemporalCell? "d" (some "")
    { mode := .utc } .utcMillis = .ok none

/-! ### No D3 capability: typed error

`TemporalCap.jsDate` has `d3Format := none`. Requesting a patterned
parse produces `.noD3Capability`, not a silent fallback. -/

#guard parseTemporalCell "d" "2025-01-15"
    { mode := .utc, pattern := some "%Y-%m-%d" }
    .jsDate =
  .error (.noD3Capability "d")

-- Same input with standard cap succeeds (confirms the cap matters)
#guard (parseTemporalCell "d" "2025-01-15"
    { mode := .utc, pattern := some "%Y-%m-%d" }
    .utcMillis).isOk = true

/-! ### Injected D3 capability: cap.d3Format is used, not hardcoded standard

A custom cap whose `parse` always returns `unexpectedEnd` proves that
`parseTemporalCell` dispatches through `cap.d3Format`, not through a
hardcoded `D3FormatCap.standard`. -/

private def alwaysFailCap : TemporalCap :=
  { timezoneModel := .utcOnly
    maxPrecision := .millisecond
    preEpoch := .allow
    d3Format := some {
      classifyPattern := D3FormatCap.standard.classifyPattern
      format := D3FormatCap.standard.format
      parse := fun _ _ => .error .unexpectedEnd
    } }

-- Input that standard cap parses successfully, but injected cap fails
#guard (parseTemporalCell "d" "2025-01-15"
    { mode := .utc, pattern := some "%Y-%m-%d" }
    alwaysFailCap) =
  .error (.d3ParseError "d" "2025-01-15" .unexpectedEnd)

/-! ### Row parsing: mixed temporal and non-temporal fields -/

private def testRow : Silmaril.Formats.VegaLite.Data.InlineRow VLDatetime :=
  [ ("date", CellValue.string "2025-01-15"),
    ("value", CellValue.number ⟨false, 42, 0⟩),
    ("ts", CellValue.null) ]

private def testParseMap : FieldParseMap :=
  [ ("date", { mode := .utc, pattern := some "%Y-%m-%d" }),
    ("ts", { mode := .utc, pattern := some "%Y-%m-%dT%H:%M:%S" }) ]

#guard (parseTemporalRow testParseMap testRow 0 .utcMillis).isOk = true

-- date field parsed, ts field is null
#guard (parseTemporalRow testParseMap testRow 0 .utcMillis) =
  .ok [("date", some ⟨1736899200000000000⟩), ("ts", none)]

/-! ### Row parsing: type mismatch (modeling policy: numbers rejected) -/

private def badRow : Silmaril.Formats.VegaLite.Data.InlineRow VLDatetime :=
  [ ("date", CellValue.number ⟨false, 42, 0⟩) ]

#guard parseTemporalRow [("date", { mode := .utc })] badRow 0 .utcMillis =
  .error (.notAString "date" 0)

/-! ### Pinned loader smoke: matches Vega v5.30.0 `read.js` behavior

These assertions model the Vega loader's temporal parse semantics
for the **formalized subset**. See modeling policies in module doc.

Ref: `packages/vega-loader/src/read.js`, `packages/vega-util/src/toDate.js` -/

-- read.js: "date" bare → toDate(input) → Date.parse(input)
-- Modeled as: projectText (RFC 3339 subset)
-- RFC 3339 with explicit Z offset:
#guard (parseTemporalCell "d" "2025-01-15T00:00:00Z"
    { mode := .date }
    .utcMillis) =
  .ok ⟨1736899200000000000⟩

-- read.js: "utc:%Y-%m-%d" → utcParse("%Y-%m-%d")(input)
-- D3 parse + UTC interpretation, bypasses toDate:
#guard (parseTemporalCell "d" "2025-01-15"
    { mode := .utc, pattern := some "%Y-%m-%d" }
    .utcMillis) =
  .ok ⟨1736899200000000000⟩

-- read.js: "date:%H:%M:%S" → timeParse("%H:%M:%S")(input)
-- Clock colons in pattern preserved by first-colon split:
#guard parseDirective "date:%H:%M:%S" =
  .ok (some { mode := .date, pattern := some "%H:%M:%S" })
