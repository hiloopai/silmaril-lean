# Ordered SQLite datetime institution adapter

The `Ordered` adapter reuses the SQLite datetime observation institution and the
fixed adapter’s dispatch, call and outcome types. A signature is any subset of
`date`, `time`, `datetime`, `julianday`, `unixepoch`, `strftime` and `timediff`.
`localtime` and `utc` are modifiers passed in the call’s arguments. Signature
inclusion preserves the arguments and the entire context. The adapter’s
restriction and satisfaction laws apply to every inclusion and every sentence
built from observations, conjunction and negation.
[Adapter declarations](../../../Silmaril/Project/Formats/SqliteDateTime/Ordered/Defs.lean) ·
[Adapter laws](../../../Silmaril/Project/Formats/SqliteDateTime/Ordered/Thms.lean) ·
[Abstract institution](../../../Silmaril/Machine/SQLite/DateTime/Institution/Defs.lean)

The context carries `Effects.SQL.Context` (limits, purity, VFS selection,
clock scope and localtime profile), the incoming `ClockCache`, the initial host
state and a stateful `Interaction.Allows` relation for replies. That relation
may refuse requests or permit multiple replies. `Context.Runs` retains the
raw source result, ordered requests and replies, outgoing cache and final host
state. A SQL atom holds exactly when some such run yields its outcome. SQL NULL
is a value observation, and a source SQL error is an error observation. A
completed `.unsupported` run yields no observation. A request with no allowed
reply prevents that path from completing. Negation of one atom denies that
particular outcome, which can also be absent when another outcome is possible.
Pass the outgoing cache and host state to the next call when modeling the same
execution. Use `ClockCache.beginStep` for a fresh VDBE execution.
[Ordered source evaluator](sqlite-datetime-effects-sql.md) ·
[Run semantics and profiles](sqlite-datetime-effects.md)

The adapter inherits the ordered source profile. In the release profile,
`strftime` with an omitted time-value can format reset fields from a positive
out-of-range clock reading. The explicit `now` input goes through the range
check and returns SQL NULL. A modifier that overflows signed iJD arithmetic
can complete with `.unsupported .modifiers`. Coverage follows the source
models for defined C arithmetic, allocator behavior, VFS and CRT replies, and
registered scalar calls. Failures loading bound values before scalar dispatch,
bare current-time keywords, alternate registration under
`SQLITE_OMIT_DATETIME_FUNCS`, VM scheduling and allocation failure are outside
the adapter’s scope. The fixed-offset theorem is for explicit
numeric suffixes on a nominal proleptic Gregorian millisecond grid. SQLite’s
iJD origin is Julian day zero at noon. Rebasing at `2440587.5` makes Unix epoch
midnight zero, with 86,400,000 nominal milliseconds per day. Physical elapsed
time needs an admitted pair of endpoints and an explicit leap history. Dynamic
timezone replies use the supplied host interpretation.
[Ordered clock-range coverage](sqlite-datetime-effects-sql.md#omitted-time-strftime-and-the-clock-range) ·
[Pure profile](sqlite-datetime-pure.md) ·
[Fixed-offset laws](../../../Silmaril/Project/Formats/SqliteDateTime/Thms.lean) ·
[Physical elapsed comparison](sqlite-datetime-nominal-leap.md)

## Verification

The adapter checks cover ordinary results for all seven names, SQL NULL and
wrong arity, a clock read followed by a host-state-dependent localtime lookup,
and the omitted-time clock range case. The adapter checks the trace and SQL
observations for a below-grid `start of month` reset with and without `localtime`.
The source regressions cover all three `start of` modifiers at both grid bounds,
including the SQL NULL controls and recovery at Unix second `946684800` under a
UTC provider. The adapter also checks a completed unsupported run and an
unanswered clock request.
[Lean checks](../../../Silmaril/Project/Formats/SqliteDateTime/Ordered/Checks.lean) ·
[Source regressions](sqlite-datetime-effects-sql.md#modifiers-after-a-calendar-reset)

```sh
lake build --wfail +Silmaril.Project.Formats.SqliteDateTime.Ordered.Checks \
  +Silmaril.Project.Formats.SqliteDateTime.Checks \
  +Silmaril.Formats.Sqlite.DateTime.Effects.SQL.Tests
bash tests/formats/sqlite-datetime-effects/run.sh
```
