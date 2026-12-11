# SQLite 3.54.1 fixed date/time core

This module models SQLite 3.54.1 `date`, `time` and `datetime` for a fixed time-value
without modifiers. The source is [`src/date.c` at Fossil `555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76)
([Git mirror `57520227c95396ce39ba6ecaac8d475b78dd3964`](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c)).

## SQL boundary

Import `Silmaril.Formats.Sqlite.DateTime.Defs`. The namespace is
`Silmaril.Formats.Sqlite.DateTime`.

```lean
Evaluator (Context : Type) := Context → Function → List SqlValue → EvalResult
evalFixed : Function → List SqlValue → EvalResult
Function.acceptsArity : Function → Nat → Bool
```

`SqlValue` is `Silmaril.SQLite.Relational.SqlValue`. `Function` covers `date`,
`time`, `datetime`, `julianday`, `unixepoch`, `strftime` and `timediff`. SQLite
registers `timediff` with arity two and the other six as variadic. The arity
check models registration. A connection's argument limit is a separate input
for a full SQL evaluator.

`EvalResult.value .null` is a SQL result, including for an invalid fixed
value or an iJD outside the supported range. `EvalResult.sqlError` models SQL
errors, with a separate constructor for wrong arity and a runtime code and
message for execution errors. `EvalResult.unsupported` identifies a missing
operation or a value outside the fixed observation profile. The evaluator
also observes unconditional NULL cases, including `strftime()` and an
explicit NULL first argument at an accepted arity.

The fixed profile reads UTF-8 TEXT or BLOB bytes in a UTF-8 connection and
stops at an embedded NUL, just as the C parser does. Results are UTF-8 TEXT or
SQL NULL. The profile excludes numeric values and numeric TEXT conversion,
UTF-16 transcoding, modifiers, `now` and its aliases, statement clock and
purity checks, platform timezone lookups, and connection errors such as
allocation and length-limit failures. `julianday`, `unixepoch`, `strftime`
and `timediff` evaluation are future consumers of the same boundary. Context
and platform oracles can be defined in separate modules. The abstract
[`Machine.SQLite.DateTime.Institution`](../../../Silmaril/Machine/SQLite/DateTime/Institution/Defs.lean)
can use an adapter that maps its seven function names to `Function` and
observes the `.value` and `.sqlError` cases.

## Date state and arithmetic

- `IJD` counts integer milliseconds from Julian day zero at noon. The SQL
  range runs from `0` through `464269060799999`, inclusive. The Unix epoch is
  `210866760000000`. `splitIJD` yields a signed epoch day and a millisecond of
  day in `[0, 86400000)`. Intermediate iJD values can lie outside the range.
- `DateState.iJD`, `ymd`, `hms` and `rawSeconds` represent the source validity
  and raw-number flags. `hms.seconds` retains binary64 seconds. An absent
  timezone and an explicit zero offset have the same numeric offset, while
  only the explicit suffix sets `isUtc`. The state also carries `isLocal`,
  `useSubsec` and the day overflow `nFloor` for future callers.
- `parseFixedText` recognizes the fixed date and time forms. `parseFixedTime`
  exposes the source time grammar for reuse by signed time modifiers. Date
  syntax admits day fields through 31, repeated uppercase `T` and ASCII
  whitespace after the date, and an adjacent time with no separator. Time
  syntax admits `HH:MM`, optional `:SS` and a decimal fraction after the
  seconds. It accepts `Z` or `z` and offsets through `±14:59`. `24:00` advances
  the date when the lower fields are zero. For a date with a leading minus
  sign, the parser advances the unsigned fields before applying that sign.
- A nonzero offset in a full date-time calls `computeJD` during parsing. A
  time-only parse leaves the offset pending. `computeJD` defaults the civil
  day to 2000-01-01 or 2000-01-02 for time-only `24:00`. It reuses the shared
  Gregorian month start and adds the supplied day index, accounting for
  February 30-style overflow. It rounds the time to milliseconds, applies
  the offset, and clears both civil caches for a nonzero offset.
- `computeYMD` and `computeHMS` fill only missing caches. `computeYMD_HMS`
  preserves the source's YMD-first order. `finish` performs the range check
  after the modifier stage and clears a cached day over 28 for one time-value
  argument. `renderCivil` consumes the resulting state. These operations
  describe the reachable fixed-input states. The state API stops on stored
  errors and uses ordinary Gregorian months 1 through 12 for civil-to-iJD
  conversion. Callers constructing other states provide their own domain
  checks and any source-specific error recovery.
- Fraction parsing follows the binary64 dependency chain in `parseHhMmSs`.
  Each digit uses `numerator * 10 + ascii - '0'`, and scale is multiplied by
  10 at each step. SQLite divides, caps the fraction at `0.999`, adds whole
  seconds, and then truncates `seconds * 1000 + 0.5` when computing iJD. Cached
  HMS retains the original seconds until rederived from iJD. If a very long
  fraction causes a NaN to reach the integer conversion, the fixed evaluator
  reports `.nonfiniteFraction` because C does not define that conversion.

## Verification

```sh
lake build --wfail +Silmaril.Formats.Sqlite.DateTime.Tests
```

`Thms.lean` checks the exact epoch, offsets, iJD range and grid, and selected
normalizations. `Tests.lean` exercises parser acceptance and rejection,
source flags, day and timezone rollover, boundary values, the binary64
half-millisecond threshold, and all three SQL result categories.

The differential check compiled the repository's pinned amalgamation
(`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`, SHA-256
`0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`) on
x86-64 with `cc -O2 -ffp-contract=off`, and checked `sqlite3_sourceid()`.
The observation context was a UTF-8 in-memory database, `TZ=UTC`,
`LC_ALL=C`, and a prepared `SELECT date(?1), time(?1), datetime(?1)` with
bound TEXT inputs. A C probe also observed the fixed parser's cache flags,
pending offset, day overflow, binary64 seconds bits when HMS is valid, and
computed iJD. The 18,047 inputs and 54,141 SQL observations agreed. The cases
include the documented controls, all half-millisecond thresholds with neighboring decimal strings at three whole seconds, and a
seeded mix of valid and malformed fields. An exhaustive C calendar check
compared SQLite's `computeJD` on 176,556 month starts and `computeYMD` on
5,373,485 supported civil days with the Gregorian year and month rules.
