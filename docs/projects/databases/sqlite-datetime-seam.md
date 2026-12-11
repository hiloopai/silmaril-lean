# SQLite datetime public seam for the concrete institutions bridge

The proposed interface gives concrete institutions a parameterized SQLite scalar model with
explicit host replies.

**Source pin.** SQLite **3.54.1**, `sqlite_source_id() = 2026-10-16 14:45:20
555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`. The native profile is
x86-64 Linux SysV LP64, GCC 14.2.0-19, glibc 2.41, full datetime support,
`HAVE_LOCALTIME_R=1` and floating-point contraction disabled. Context supplies the clock and
local-time replies. [Fossil
check-in](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76)
· [Main API
baseline](https://github.com/hiloopai/silmaril-lean/tree/404bcfb9c037ab5f6885d06db9e4393bfb29105c)
· [Source and coverage](sqlite-datetime.md)

| Owner | Proposed responsibility |
| --- | --- |
| `Silmaril/Semantics/SQLite/DateTime/Defs.lean` | Function and call tags, value and outcome boundary, context and effect requests. Reuse `Silmaril.Semantics.SQLite.Relational.Value.Defs`. |
| `Silmaril/Formats/Sqlite/DateTime/Defs.lean` | Executable evaluator, with `Grid`, `Input`, `Number`, `Modifier`, `Format`, `Difference` and `Zone` subtopics. Start with Gregorian and explicit calendar text. |
| `Silmaril/Machine/SQLite/DateTime/Defs.lean` | Later SQL and VFS adapter for prepare admission, per-step clock-cache reset, VFS version dispatch and VDBE purity context. |
| Concrete institutions consumer | Parameterize the scalar interpreter over the Semantics seam. Logic can express the abstract model. A region that can import both Logic and Formats, such as Languages, can instantiate it with the evaluator. [Region map](https://github.com/hiloopai/silmaril-lean/blob/404bcfb9c037ab5f6885d06db9e4393bfb29105c/regions.toml) · [Institution boundary](https://github.com/hiloopai/silmaril-lean/blob/404bcfb9c037ab5f6885d06db9e4393bfb29105c/docs/projects/datetime-architecture.md#institution-boundary) |

## Hard imports and optional bridges

- `Grid` uses [Gregorian](../../../Silmaril/Numeric/Gregorian/Defs.lean)
  for civil dates and epoch days. Prove epoch alignment, the bounded
  millisecond split and agreement with SQLite's Gregorian conversion on
  admitted fields. Establish spill as the first day of the month plus the
  day index. [Typed ticks](../../../Silmaril/Numeric/Timestamp/Defs.lean)
  can expose nominal instant or local readings.
- `Input` and `Number` need SQLite value-to-text coercion, byte/NUL and
  encoding semantics, decimal input and exact binary64 operation order.
  Main's [IEEE operations](../../../Silmaril/Numeric/Ieee754/Operations.lean)
  supply binary64 arithmetic. The
  [single-conversion laws](../../../Silmaril/Numeric/UnixRepresentation/Binary64/Thms.lean)
  apply where a compatibility proof establishes the same rounding. The
  [ISO8601 text profile](../../../Silmaril/Formats/ISO8601/Defs.lean)
  can supply an agreement theorem on its common grammar.
- `Modifier`, `Format` and `Difference` need signed C quotient/remainder,
  bounded shifts, floor debt and cache laws, ISO week and signed padding
  agreement, and guarded timediff replay. Main's
  [Gregorian ISO coordinates](../../../Silmaril/Numeric/Gregorian/ISODate/Defs.lean)
  supply the common ordinal and week projections. The
  [POSIX formatter](../../../Silmaril/Formats/PosixStrftime/Defs.lean)
  is an optional comparison on common directives and supported years.
- `Zone` needs exact queries, equivalent-year mapping and the bounded
  inverse. The main [zone scheduler](../../../Silmaril/Numeric/TimeZone/Defs.lean),
  [TZif database](../../../Silmaril/Formats/TZif/Database/Defs.lean) and
  [signed DST policies](../../../Silmaril/Numeric/TimeZone/Policy/Defs.lean)
  can supply bounded adapters or comparison laws. The signed-leap and
  physical clock models are optional projections. On the examined main,
  the file/record codec and relational executor have no datetime
  dependency. The existing [storage bridge](../../../Silmaril/Machine/SQLite/Relational/Bridge/Defs.lean)
  can pass decoded SQL values to future scalar calls.

The first slice needs the main SQL value carrier and Gregorian definitions.
The [language datetime profiles](https://github.com/hiloopai/silmaril-lean/pull/5557)
are adjacent contracts. A later common-domain comparison can use their
selected platform observations.

## Call and observable outcome

- The function tag has seven constructors, `date`, `time`, `datetime`, `julianday`,
  `unixepoch`, `strftime` and `timediff`. Use the tag and an ordered `List SqlValue`.
  Positional omission is represented by the arity, and an explicit NULL has its own value.
  The SQL adapter can model the three current-time keywords as registrations that call the
  corresponding renderer with a VFS clock reading.
- Reuse `SqlValue.null`, `.integer Int64`, `.real Real`, `.text Text` and `.blob ByteArray`.
  Comparison can observe exact REAL bits, including signed zero, and the textual encoding
  and bytes. Main’s `SqlValue.ofRealBits` maps NaN to SQL NULL, and `Value.toSql` can
  project opaque pointer values when an adapter needs that observation. [Main value
  header](https://github.com/hiloopai/silmaril-lean/blob/404bcfb9c037ab5f6885d06db9e4393bfb29105c/Silmaril/Semantics/SQLite/Relational/Value/Defs.lean)
- Use `Except SqlError SqlValue`. A successful SQL NULL is `Except.ok .null`, including
  malformed input, an unsupported substitution and ordinary out-of-range dates. An error
  carries its phase (prepare or step), the SQLite primary result code and a stable reason,
  with diagnostic bytes for comparisons that require them. Wrong `timediff` arity is prepare
  `SQLITE_ERROR`. Local-time failure and prohibited dynamic schema use are step
  `SQLITE_ERROR`. The first partial evaluator can publish an admission guard so that SQL
  NULL predictions apply on its supported domain. [Registration and
  dispatch](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=1882)
- Observe exact return class and payload. Date/time/format/difference calls return UTF-8
  TEXT on success, `julianday` returns REAL, and `unixepoch` returns INTEGER or REAL
  depending on subsec. `strftime()` returns SQL NULL. `strftime(format)` asks for now if the
  format materializes as non-NULL. `timediff` takes two arguments, and its shared parser
  admits explicit `now`. [Function outputs](https://sqlite.org/lang_datefunc.html)

## Context and effects

- **Call context.** Carry ordinary execution or a pure schema context (CHECK, generated
  column, index). Each dynamic branch checks this before taking its effect. Keep configured
  limits in the adapter profile wherever it promises corresponding errors.
- **Clock context.** The scalar seam requests current time as a signed iJD in nominal Julian
  milliseconds. The response carries either VFS failure or the returned iJD. The adapter
  chooses `xCurrentTimeInt64` or the legacy binary64 JD fallback, then shares a cached
  nonzero result among evaluated calls within the same `sqlite3_step()`. Failure or zero
  leaves the cache available for retry. The cache starts fresh when VDBE execution enters
  again, while constant expressions may be evaluated only once. A single fixed iJD suffices
  for single-call laws on the domain where it represents a successful clock reply. [VFS
  contract](https://sqlite.org/c3ref/vfs.html) · [Cache
  source](https://sqlite.org/src/file?name=src/vdbeapi.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=1173)
- **Local-time context.** Accept signed Unix whole seconds, possibly in SQLite’s equivalent
  year. Return broken-down Gregorian year/month/day/hour/minute/second or failure. Use a
  scripted reply sequence or a fixed provider with stated support. The evaluator owns year
  mapping, millisecond carry, provenance flags and the bounded `utc` inverse over that
  forward oracle. Optional trace retains ordered queries and replies, failures and cache
  events. A failed call can have a nonempty trace. [Local-time
  source](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=632)
  · [UTC
  inverse](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=904)

For the bridge, the starting observation is **call + fixed context → typed SQL outcome**,
with trace as an optional projection. Guard cross-profile laws on a common domain. Signed
leap, physical elapsed time and historical timezone guarantees have their own assumptions.
The upstream native tests and the [fixed-context
probe](../../../tests/formats/sqlite-datetime/README.md) establish the reference observations
for this proposal.
