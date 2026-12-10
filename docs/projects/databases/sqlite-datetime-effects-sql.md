# Ordered SQLite datetime calls

`Effects.SQL.eval` composes the pure SQLite 3.54.1 parser, modifier, finishing
and output stages with the clock and zone effect programs. It receives the
registered function, its ordered SQL values, a build and execution context,
and the current statement cache. It returns an interaction producing an
`EvalResult` and the updated cache. The same `Interaction.Runs` and
`Interaction.run` APIs apply to the composed call. The relation admits
stateful, partial and nondeterministic interpretations.
[SQL header](../../../Silmaril/Formats/Sqlite/DateTime/Effects/SQL/Defs.lean) ·
[Pure stages](sqlite-datetime-pure.md) ·
[Effects and source pin](sqlite-datetime-effects.md)

The adapter checks admission first. For `strftime` it materializes the
format before requesting time, evaluates the datetime arguments before
scanning the directives, and distinguishes an omitted time-value from an
explicit NULL. For `timediff` it evaluates the target before the source and
threads the same cache through both. Modifiers run left to right and stop on
the first failed transition. The three bare current-time keywords use
`evalCurrentKeyword` in a full datetime build. Pass the updated cache to the
next call in the same VDBE execution and use `ClockCache.beginStep` at
execution entry. STAT4 calls without a VDBE use its fresh clock slot and
bypass the VDBE purity check. Expression hoisting and the rest of the VM
remain at the caller boundary, including failures loading bound values before
scalar dispatch.

A nonpositive reading yields SQL NULL. Positive out-of-range VFS readings
are rejected by the explicit `now` path. The omitted-time path follows the
C early return, including the zeroed civil output for `date` and `datetime`.
Argument admission retains the shared `SqlError.wrongArity` observation
for both the configured argument limit and a wrong function arity. The
effects and pure profiles give the remaining source-definedness and
engine limits.

## Modifiers after a calendar reset

For a date with iJD below zero, the `end of` modifiers can reset YMD and
still install HMS 23:59:59.999. Finishing while the error flag remains
set returns SQL NULL. When `localtime` follows, SQLite can recompute iJD,
look it up, and clear the error on success. From `datetime(0,'-1 day',…)`,
the `end of day` and `end of year` callbacks receive Unix second
`946771199`. `end of month` computes with the default date and subtracts
one day, sending `946684799`. All three retain the 999 ms remainder.
The native fixture supplies UTC civil fields through the reentrant
callback shim and checks each adjacent SQL NULL control. The guarded
state checks for day and year also require the error and iJD caches to
clear, YMD/HMS to come from the callback plus the millisecond remainder,
and local provenance to be set. Recomputing iJD from those fields gives
the recovered instant.
[Pinned modifier](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L794-L835) ·
[Native fixture](../../../tests/formats/sqlite-datetime-effects/native.c)

The `start of day`, `start of month` and `start of year` branches
install midnight after a YMD reset. In the fixtures outside either
end of the iJD interval, each callback receives Unix second
`946684800` and the UTC provider yields `2000-01-01 00:00:00.000`.
The corresponding calls without localtime return SQL NULL.
[Pinned start branch](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L968-L1010)

The weekday branch also recomputes the default iJD after a YMD range
reset. `datetime(0,'-1 day','weekday +1',…)` then advances to Monday
2000-01-03 and sends Unix second `946857600` to localtime. A year shift
to 12000 instead resets the JD computation. A following fixed-unit
`+1 day` recomputes iJD from the default date and sends `946771200`
(2000-01-02). Both cases retain the error through pure modifiers and
return SQL NULL if evaluation finishes before a successful localtime.
The ordered suite also checks the later pure alignment of
`timediff('2023-03-01','2023-01-31')` as `+0000-00-29 00:00:00.000`.
[Pinned weekday and numeric modifiers](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L939-L1168)

A cached civil date can also have a negative iJD before weekday
adjustment. SQLite keeps the signed weekday remainder in that case.
For `'-4713-11-20', 'weekday 6'`, the positive direction reaches
`-4713-11-29 00:00:00` before any callback. Localtime queries Unix second
`943833600` through the mapped year. A following `+1 second, utc`
queries `943833601` and retains the recovered civil date. The separate
`weekday -6` control returns SQL NULL. A following `+400 days`
brings that path into range. It queries `977788800` and renders
`-4712-12-26 00:00:00.000` under the same UTC callback.
[Pinned weekday dispatch](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L942-L960)

After the same invalid-year reset, a structured `+01:00` uses the
default date and queries Unix second `946688400`. `+0001-00-00` queries
`978307200`, while `+0001-00-00 01:02:03.004` queries `978310923` and
carries 4 ms. `floor` and `ceiling` after the below-grid end of day
preserve Unix second `946771199` and 999 ms. The corresponding calls
without localtime return SQL NULL. For these five shifts, the ordered
comparisons also check the matching valid-date text without a callback.
A continuation through `'+1 second', 'utc'` queries the original localtime
second and then the next second, preserving the fractional millisecond
part of the recovered date.

## Signed localtime remainders

A negative intermediate iJD can reach localtime before the final range
check. The year mapping chooses the backend request, but the returned
seconds inherit the original signed millisecond remainder. For
`0, '-1 day', '+00:00:00.001', 'localtime', 'subsec'`, the UTC callback
receives `946684800` and the direct datetime renderer emits
`0000-01-01 00:00:00.''(`. The direct time renderer uses the same signed
digit bytes. The ordered probes check neighboring remainders, whole
seconds, the separate `strftime` observation, and NULL without localtime.
[Pinned conversion and renderer](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L1273-L1348) ·
[Shared Pure renderer](sqlite-datetime-pure.md)

## Omitted-time strftime and the clock range

For every successful signed 64-bit VFS reading `jd` with
`464269060799999 < jd ≤ 9223372036854775807`, the omitted time-value path
`strftime(format)` accepts the positive sample without the final `isDate`
range check. A non-NULL format is needed to reach this path. The nearby
`strftime(format, 'now')` does run the range check and returns SQL NULL.
The VFS documentation specifies the Julian-millisecond coordinate and
method dispatch. The scalar's supported calendar range is a separate
source check.
[VFS clock contract](https://sqlite.org/c3ref/vfs.html) ·
[Pinned `isDate`](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=1184)

In `strftimeFunc`, the initial `computeJD` sees a valid cache flag and
performs no arithmetic on the sample. Next `computeYMD` compares the iJD
to its range and zeroes the object via `datetimeError`. `computeHMS` then
recomputes iJD for the default date, 2000-01-01 00:00:00, and fills HMS.
The YMD cache stays invalid and its fields stay zero. Hence even
`INT64_MAX` never reaches the fractional or calendar arithmetic in the
formatter. This order matters for the C signed-overflow domain.
[Pinned cache reset and `computeJD`](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=250) ·
[Pinned YMD/HMS conversion](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=482) ·
[Pinned formatter](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=1487)

- The pinned release build disables assertions. The documented directives
  are defined on the reset state under the existing allocator and length
  profile. Direct field reads give `%F = 0000-00-00` and
  `%T = 00:00:00`. The recomputed iJD gives `%J = 2451544.5` and
  `%s = 946684800`. The ISO week projection gives `%G-%V = 1999-52`.
  `%j`, `%U` and `%W` compute against the default January 1 and yield
  `001`, `00` and `00`. Literal text and `%%` follow the same scanner.
- In `SQLITE_DEBUG` builds, reaching `%j`, `%U` or `%W` after the reset
  fails the `jan01.validYMD` assertion in `daysAfterJan01`. This is a
  process abort in the asserting profile. `%V` passes a copy with valid
  YMD after shifting to Thursday. The other documented directives avoid
  this assertion. The domain boundary is the directives actually reached
  in the C-string prefix. For example, an unknown directive before `%j`
  yields SQL NULL, while `%j` before the unknown directive aborts in the
  asserting profile. The Lean SQL adapter models the release profile.
- Unknown and dangling directives yield SQL NULL in the release profile.
  A format that exceeds the configured length budget can yield
  `SQLITE_TOOBIG`. An unknown directive after the budget is exceeded
  still yields SQL NULL. A NULL format short-circuits before the clock.
  [Pinned directive helpers and scanner](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=1416)

This range argument is specific to `strftime`. The omitted-time
`time()` path calls `computeHMS` without a prior YMD reset, so its
source-defined arithmetic requires `jd ≤ INT64_MAX - 43200000` on a
positive sample. The observation profile assumes defined C arithmetic
for that call.
[Pinned `timeFunc`](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=1328)

The ordered SQL regressions compare typed output and callback queries with
the pinned C observations for clock-backed calls, clock-plus-localtime
pipelines, early NULL and late format rejection, mapped years, folds, gaps
and a fourth-probe failure. The clock-range cases cover the last valid
iJD, first invalid iJD, and `INT64_MAX`, with all 27 directive spellings
on the invalid samples. Lean also exercises left-to-right cache and
provenance changes. The executable/relational equivalence applies to the assembled
interaction, and every UTC search within it satisfies the solver bounds. The selected C comparisons
exercise conformance with the release, while the proofs concern the Lean
model and its explicit interpretations.
[SQL regressions](../../../Silmaril/Formats/Sqlite/DateTime/Effects/SQL/Tests.lean) ·
[Native fixture](../../../tests/formats/sqlite-datetime-effects/native.c) ·
[Baseline native fixture](../../../tests/formats/sqlite-datetime/README.md)

```sh
lake build --wfail +Silmaril.Formats.Sqlite.DateTime.Effects.SQL.Tests
bash tests/formats/sqlite-datetime-effects/run.sh
```
