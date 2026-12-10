# SQLite 3.54.1 pure datetime

The executable API is [Pure/Defs.lean](../../../Silmaril/Formats/Sqlite/DateTime/Pure/Defs.lean).
It takes the existing SQLite storage values and uses the fixed datetime core's civil
parser, calendar arithmetic and cache transitions.
[Core](sqlite-datetime-core.md) · [Coverage baseline](sqlite-datetime.md) ·
[SQLite Fossil source](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76) ·
[SQLite Git source](https://github.com/sqlite/sqlite/tree/57520227c95396ce39ba6ecaac8d475b78dd3964)

## Effects interface

The signatures below are in `Silmaril.Formats.Sqlite.DateTime.Pure`. `Stage α` is
`Except StageError α`, where `.null` yields SQL NULL and `.unsupported reason` records
an operation outside the modeled domain.

```lean
admit (limits : Limits) (function : Function) (argc : Nat) : Except AdmissionError Unit
materializeText (value : SqlValue) : Option ByteArray
parseInitial (arg : Option SqlValue) : Stage Initial
supplyCurrent (request : CurrentTime) (reply : Option IJD) : Stage DateState
applyModifier (index : Nat) (value : SqlValue) (state : DateState) : Stage ModifierStep
finish (argc : Nat) (state : DateState) : Stage DateState
output (limits : Limits) (function : Function) (format : ByteArray) (state : DateState) : EvalResult
outputDifference (limits : Limits) (target source : DateState) : EvalResult
eval (limits : Limits) (function : Function) (args : List SqlValue) : EvalResult
```

Resolve arity first. For `strftime`, return NULL if the format is missing or
materializes to NULL, then evaluate the time-value and modifiers. For each input,
`parseInitial` yields `.state state` or `.current request`, with distinct requests
`.omitted`, `.now` and `.subsec`. Check purity before obtaining a clock reply and pass
that reply to `supplyCurrent`. Omission takes SQLite's early return and bypasses
`finish`. An explicit time-value goes through each one-based modifier and then
`finish`, which counts the time-value and its modifiers. For `.zone operation state`
from `applyModifier`, check purity before examining provenance. Resume at the
following modifier with the returned state. SQLite can update the civil caches or
iJD after a calendar computation sets the error flag. The modifier step retains
those updates for a subsequent zone operation, and `finish` returns NULL if the
error flag is still set. For `timediff`, finish the two input
values separately, target first, before calling `outputDifference`.

`admit` distinguishes an excessive argument count from wrong registered arity.
`eval` projects both to the core's prepare-error constructor `.wrongArity`.
Consumers that compare prepare diagnostics can use `admit` directly.

The profile models the direct-amalgamation Linux x86-64 build in the baseline, with
SQLite's length and function-argument limit clamps and 17-digit alternate-form REAL
stringification. The SQL carrier holds logical storage values after binding. Pointer
objects can project through `Value.toSql`, and NaN maps to NULL through
`SqlValue.ofRealBits`. UTF-16 translation assumes `SQLITE_REPLACE_INVALID_UTF` is
disabled. UTF-8 and BLOB input retain bytes through the first NUL seen by the datetime
parser. Format literals preserve the original bytes.

For a bound scalar call on a UTF-8 connection, `eval` applies the input byte limit
before dispatch, including bytes after an embedded NUL and the UTF-8 representation
of translated text. The staged parser and formatter accept values already admitted by
their caller. SQLite output limits include the terminating byte and printf scratch reservation
during `strftime` buffer growth. The capacity model uses the 8-byte rounding of
SQLite's size-tracking allocator in the direct-amalgamation build. Other allocator
profiles and allocation failure are outside this model. Host time, VDBE context,
local-time oracle replies, and binding transformations such as a UTF-16 BOM are
adapter responsibilities. The pure evaluator reports clock and zone delegation as
unsupported when reached.

## Checks and scope

```sh
lake build --wfail +Silmaril.Formats.Sqlite.DateTime.Pure.Tests +Silmaril.Formats.Sqlite.DateTime.Tests
LC_ALL=C TZ=UTC0 python3 -I tests/formats/sqlite-datetime/pure/check.py
bash tests/formats/sqlite-datetime/run.sh
```

The differential runner checks the manifest hashes and runtime source ID. It binds
storage values through the C API and compares result classes, UTF-8 bytes, REAL bits,
prepare outcome and step error code. The additional C entry point observes
`sqlite3AtoF` before conversion to Julian milliseconds. The checks use the baseline's
direct build flags and default connection floating-point digit setting.

| Release behavior | Lean implementation | Checks |
| --- | --- | --- |
| Initial civil, numeric, NULL and byte inputs | [Input](../../../Silmaril/Formats/Sqlite/DateTime/Pure/Input.lean), [Number](../../../Silmaril/Formats/Sqlite/DateTime/Pure/Number.lean) | Bound int64 endpoints and binary64 cut neighbors, decimal exponent sweep, malformed text, UTF-16LE/BE, invalid UTF, NUL and BLOBs. Independent decimal and REAL-to-text comparisons exercise both conversion directions. |
| Ordered deterministic modifiers and raw state | [Modifier](../../../Silmaril/Formats/Sqlite/DateTime/Pure/Modifier.lean) | All six units, calendar and clock offsets, named boundaries, weekday signs, raw numeric modes and placement, cache and floor chains, large in-range int64 shifts that cancel. |
| Outputs, directives and limits | [Format](../../../Silmaril/Formats/Sqlite/DateTime/Pure/Format.lean) | All 27 directives including percent, unknown and dangling directives, format coercion, ISO year edges, scratch reservation, UTF-8 output lengths and the 30-byte minimum connection limit. |
| Directional difference | [Difference](../../../Silmaril/Formats/Sqlite/DateTime/Pure/Difference.lean) | Full span in both directions, millisecond replay, leap and day spill, and a two-retreat case where February 31 still falls after the March target. |
| Pure admission and Effects requests | [Defs](../../../Silmaril/Formats/Sqlite/DateTime/Pure/Defs.lean), [Tests](../../../Silmaril/Formats/Sqlite/DateTime/Pure/Tests.lean) | Both prepare failures, bound-value limits before scalar dispatch, NULL format short-circuit, ordered `timediff` input reads and provenance-preserving delegation. |

At either iJD edge, a boundary modifier can encounter a live iJD that makes
`computeYMD` reset the state. All three `start of` modifiers then install midnight
HMS. The day and year end modifiers install 23:59:59.999. The month end modifier
computes with the fallback date, subtracts a day and clears the civil caches.
Each path retains the error for the final SQL NULL or a later zone operation.
With all three caches already absent, the boundary guard returns NULL before
reaching a later zone modifier. The December 9999 month end instead resets while
computing the next month. The direct controls cover the six in-range boundaries,
both range edges and the missing-cache path.
[Pinned end branch](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L794-L835) ·
[Pinned start branch](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L968-L1010)

The same error flag also permits the cache reads and writes used by weekday,
fixed-unit, clock and structured calendar shifts, floor and ceiling. The
modifier stage follows the source's validity flags for these computations.
When `computeJD` resets the object during `computeHMS`, SQLite still fills
HMS from the zeroed iJD slot, which represents noon. The final Pure check still returns SQL NULL when the error is set.
[Pinned modifier branches](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L754-L1168)

A cached civil date before the iJD lower bound can produce a negative
weekday remainder. The weekday modifier preserves it in the day shift and
only adds seven days if the remainder exceeds the target. This allows
`datetime('-4713-11-20','weekday 6')` to reach `-4713-11-29 00:00:00`.
The negative-direction form can leave the result outside the grid, where the
final range check yields SQL NULL.
[Pinned weekday branch](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L942-L960)

A zone reply can carry a negative fractional second from the signed remainder
of an off-grid iJD. The direct `time` and `datetime` renderers use C truncation
and write ASCII `'0'` plus each signed remainder. For example, a cached
`-0.999` second gives the millisecond suffix `''(` in subsecond output.
`strftime('%f')` uses SQLite printf and emits `-0.999` for the same cache.
[Pinned localtime carry](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L646-L674) ·
[Pinned direct renderer](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L1297-L1309)

The [checked laws](../../../Silmaril/Formats/Sqlite/DateTime/Pure/Thms.lean) establish
the final iJD bounds, linear month coordinates with preserved day, composition of
integer iJD shifts and their raw/floor flags, Unix epoch flooring, and exact replay
of the signed residual from a chosen calendar anchor. Calendar-anchor selection and
reapplication of rendered `timediff` text are checked by the regression suite.
The Lean statements concern the model. The C link consists of pinned source
correspondence and differential observations.

Calls reaching a NaN-to-integer cast in civil computation return
`.unsupported .nonfiniteFraction`. A start/end boundary can replace the cached
fraction before any cast. A modifier that pushes an intermediate iJD outside signed
int64 returns `.unsupported .modifiers`, even if a later modifier would bring the
unbounded sum back into range. The underlying C signed addition is undefined there.

The Effects contract accepts signed int64 statement replies and assumes an
in-range iJD for the shared output stage. Omitted values take the early C branch,
so out-of-range positive synthetic clock readings belong to the Effects profile.
Connection-specific REAL text settings, alternative allocators, OOM, SQL parsing
and the engine's argument binding and materialization failures also remain adapter
boundaries.
