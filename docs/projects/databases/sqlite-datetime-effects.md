# SQLite 3.54.1 datetime effects

The effects header gives the clock, `localtime` and `utc` transitions over the
fixed datetime core's `DateState` and `IJD`. SQLite 3.54.1 is pinned to Fossil
`555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76` and Git
`57520227c95396ce39ba6ecaac8d475b78dd3964`. Native probes verify the corpus
amalgamation and header and check the runtime source ID.
[Effects header](../../../Silmaril/Formats/Sqlite/DateTime/Effects/Defs.lean) ·
[Source and coverage survey](sqlite-datetime.md) ·
[Fossil check-in](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76) ·
[Git check-in](https://github.com/sqlite/sqlite/tree/57520227c95396ce39ba6ecaac8d475b78dd3964) ·
[Corpus hashes](../../../corpus/sqlite/upstream.sha256)

## Backend interface

- `setCurrent` checks the VDBE purity context, asks `readClock`, and installs
  a positive iJD with UTC provenance and cleared civil caches. Clock failure,
  zero, or a negative reading rejects the date stage and gives SQL NULL.
  `readClock` retains every nonzero statement reading even if it is negative.
  A failing VFS call or zero sample permits retry. The adapter supplies
  `ClockCache.beginStep` when entering VDBE execution and passes the returned
  cache to subsequent calls in that execution. The explicit STAT4 case with
  no VDBE uses a fresh slot on each call. SQL execution and VDBE expression
  hoisting decide when the scalar is invoked.
  [`vdbeapi.c`](https://sqlite.org/src/file?name=src/vdbeapi.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=1173) ·
  [`vdbe.c`](https://sqlite.org/src/file?name=src/vdbe.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76)
- The VFS dispatch uses `xCurrentTimeInt64` only when `iVersion >= 2` and the
  method exists. The legacy method returns a binary64 Julian day. SQLite
  multiplies it by 86,400,000 in binary64 and uses the saturating,
  truncating `sqlite3RealToI64` conversion. The successful legacy reply type
  excludes NaN. The C method must supply an initialized non-NaN legacy
  out-parameter even on failure because the wrapper evaluates the
  conversion before the caller discards the output.
  [`os.c`](https://sqlite.org/src/file?name=src/os.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76) ·
  [`vdbemem.c`](https://sqlite.org/src/file?name=src/vdbemem.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76)
- `LocaltimeBuild.select` selects the omitted, reentrant, secure CRT, or
  static-buffer branch using effective `HAVE_LOCALTIME_R` and
  `HAVE_LOCALTIME_S` values and the MSVC secure CRT conditions. The
  static-buffer branch calls the native lookup before the fault override.
  Its requests record whether `SQLITE_THREADSAFE > 0` puts them in the static
  main mutex section. The other branches invoke the selected CRT or the
  alternate, or synthesize failure on a fault without an alternate.
  `SQLITE_UNTESTABLE` disables the override. Results record the six consumed
  `struct tm` fields or failure. Pointer identity, nonzero localtime status
  codes, and unread fields do not enter the date transition.
  [`date.c` dispatch](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=548)

Each typed request has its own reply type. Use `Interaction.Runs` with
`Allows` for an open interpretation, or `Interaction.run` with a partial
`Handler` for executable replay. The backend state may be a script cursor
or history. The same request may receive different replies, even within
one call. A missing reply produces no completed run. A provided failing
reply produces an event and participates in the normal result and cache
rules. Traces include callbacks in invocation order. The model fixes the
selected build, VFS method availability, purity, and fault configuration
for a conversion, while leaving replies to the provider.
[Interaction header](../../../Silmaril/Formats/Sqlite/DateTime/Effects/Interaction/Defs.lean)

## Localtime and UTC rules

- `localtimeInput` branches on iJD **before** taking whole seconds. The direct
  interval is inclusive from 1970-01-01 00:00:00.000 to 2038-01-18
  00:00:00.000. Otherwise SQLite fills civil caches in a copy, uses
  `2000 + Y % 4` with C's signed remainder, invalidates the copy's JD and
  recomputes it. It restores the year using the difference between the
  mapped and original years. A backend can cross a year boundary. The
  original iJD supplies the signed millisecond remainder, multiplied by
  binary64 0.001 and added to the returned seconds in C order. A successful
  conversion installs YMD/HMS, invalidates iJD, and clears the timezone,
  raw-second and error flags. The modifier sets local provenance and retains
  floor debt and the subsec flag.
- `zoneStep` first checks that localtime is compiled in and then checks purity,
  including on a provenance hit. Known local time skips the forward lookup
  and clears the UTC flag. Known UTC skips the inverse altogether. The
  `utc` branch starts at the original iJD, subtracts the signed error
  (recomputed local iJD minus original) before the next probe, and stops on
  zero error or after four probes. A fourth successful probe returns its
  input guess even if a residual error remains. Any failing lookup returns
  `SQLITE_ERROR` with `local time unavailable`. Successful inversion replaces
  the state with the chosen iJD and UTC provenance. This clears subsec
  display, while fractional milliseconds can remain in the iJD.
- A fold can give two UTC preimages. SQLite follows the initial guess and
  corrections. A gap can oscillate until the probe cap. Both behaviors are
  exercised under an explicit offset schedule with a 30-minute shift on
  each transition. The schedule and the initial guess determine the result
  when the provider is stable. The relation also admits stateful and
  nondeterministic providers.
  [`date.c` conversion and modifiers](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=632)

The C correspondence assumes signed `time_t` of at least 32 bits, defined
C integer arithmetic and floating-point-to-integer conversions, default
binary64 rounding and no contraction, and normalized civil fields from a
successful CRT or shim. The clock and modifier transitions cover the full
datetime registration. With `SQLITE_OMIT_DATETIME_FUNCS`, the surviving
current-time keywords use a separate `gmtime`/C `strftime` path. SQLite's OOM,
resource limits and VDBE scheduling are outside the effects interface.
Historical timezone behavior depends on the supplied provider. The Windows
DST adapter consumes the published offset profiles as inputs. Its checked
laws identify the exact direct guard and whole-second query in the two
models. The Vista profile retains its explicit row-selection assumption.
[Fixed core and its observation profile](sqlite-datetime-core.md) ·
[Windows DST profiles](sqlite-windows-dst.md) ·
[Direct-input bridge](../../../Silmaril/Formats/Sqlite/DateTime/Effects/WindowsDST/Thms.lean)

## Checked laws and native cases

Lean proves soundness and completeness of the executable handler relative to
its graph, ordered composition, monotone refinement, impossibility with no
first reply, and totality and determinism under total and functional backend
relations respectively. The clock laws cover dispatch, an empty or nonzero
statement slot, and negative cached readings. The timezone laws cover
purity and provenance no-ops, direct second bounds and the signed mapped
year range, the four-probe and eight-callback caps, early failure, correction,
convergence and last-probe behavior. The two-probe offset law requires the
same nonzero additive iJD offset at the initial and corrected guesses.
[Interaction laws](../../../Silmaril/Formats/Sqlite/DateTime/Effects/Interaction/Thms.lean) ·
[Effect laws](../../../Silmaril/Formats/Sqlite/DateTime/Effects/Thms.lean)

The pinned C runs are conformance checks for selected cases. They use GCC
14.2.0-19 and glibc 2.41 on Linux x86-64 with `LC_ALL=C` and `TZ=UTC0`.
The baseline probe checks real SQL observations including shared VFS
samples, row-producing steps, SQL NULL, purity errors, a fold, and
equivalent-year conversion. The effects probe adds negative nonzero cache
retention, a v2 VFS with no Int64 method, legacy failure and retry,
out-of-range cached-date reset, a negative mapped year, and a fourth-probe
failure on a repeated second. It builds the reentrant, static-buffer and
localtime-omitted paths. It observes the ordered CRT and alternate callback
arguments using linker shims. Secure CRT dispatch, mutex placement,
`SQLITE_UNTESTABLE`, and STAT4 behavior are modeled from source. Native
Windows CRT behavior and the use of an assumed Vista registry fallback
have no native evidence in these runs.
[Baseline oracle](../../../tests/formats/sqlite-datetime/README.md) ·
[Additional C probe](../../../tests/formats/sqlite-datetime-effects/native.c) ·
[Lean regressions](../../../Silmaril/Formats/Sqlite/DateTime/Effects/Tests.lean)

```sh
lake build --wfail +Silmaril.Formats.Sqlite.DateTime.Effects.Thms \
  +Silmaril.Formats.Sqlite.DateTime.Effects.Tests \
  +Silmaril.Formats.Sqlite.DateTime.Effects.WindowsDST.Thms
bash tests/formats/sqlite-datetime/run.sh
bash tests/formats/sqlite-datetime-effects/run.sh
```
