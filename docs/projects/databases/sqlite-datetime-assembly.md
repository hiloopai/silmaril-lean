# SQLite 3.54.1 Julian-day admission from x86-64

The retained SQLite `validJulianDay` symbol returns the existing
`Silmaril.Formats.Sqlite.DateTime.validIJD` predicate on every signed 64-bit
input. `SqliteJulianDay.first_return` assumes the object binds to the
selected ET_REL section, the section bytes are executable at the supplied base,
and the SysV return slot is ready. It proves four fallthrough retirements,
one near return with an eight-byte stack read, RAX equal to 0 or 1, and unchanged
memory. There are no record, buffer, host or floating-point accesses in this body.
[Theorem](../../../Silmaril/Elf/Corpus/SqliteJulianDay/Thms.lean) ·
[SQLite helper](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L26239)

## Existing specifications and their domains

| Lean definition or theorem | Domain and SQLite source correspondence |
| --- | --- |
| `Formats.Sqlite.DateTime.IJD`, `validIJD`, `validIJD_iff` | `IJD := Int` counts nominal milliseconds from Julian day zero at noon. `validIJD` is total on `Int` and tests the inclusive interval `[0, 464269060799999]`. The ABI proof covers the signed int64 subset including all rejected inputs. C `validJulianDay` is called by `computeYMD` and `isDate`. [Defs](../../../Silmaril/Formats/Sqlite/DateTime/Defs.lean) · [Thms](../../../Silmaril/Formats/Sqlite/DateTime/Thms.lean) |
| `splitIJD`, `midnight`, `applyTimezoneOffset`, `DateState.computeJD`, `computeYMD`, `computeHMS`, `finish` | The grid laws prove exact integer split, reconstruction and offset arithmetic. Civil conversion and finish model reachable fixed-input states and preserve saved civil/seconds caches. C uses `DateTime`, bounded Gregorian input fields, and binary64 for parts of forward and inverse conversion. Fixed-core checks and native comparisons are recorded separately. [Core contract](sqlite-datetime-core.md) · [C conversion](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L26018) |
| `Numeric.Gregorian.daysInMonth`, `CivilDate.Valid`, `CivilDate.toEpochDay?`, `CivilDate.ofEpochDay` | The shared proleptic-Gregorian layer has an exact signed epoch day and valid civil dates. `daysOfMonth` has a plausible direct correspondence on months 1–12. SQLite's internal `computeFloor` has a wider source guard that permits month zero, so its caller needs its own domain. [Gregorian](../../../Silmaril/Numeric/Gregorian/Thms.lean) · [C month helper](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L26065) |
| `DateTime.parseFixedText`, `evalFixed` | The fixed evaluator covers the stated UTF-8 civil TEXT/BLOB profile without modifiers, numeric admission or machine context. It distinguishes a typed value, SQL error and unsupported case. The branch work stages numeric admission, ordered modifiers and output, and supplies separate clock and zone replies. Its proofs and native comparisons have their own scope. [Fixed SQL profile](sqlite-datetime-core.md) · [Pure stages](https://github.com/hiloopai/silmaril-lean/pull/5598) · [Effect contracts](https://github.com/hiloopai/silmaril-lean/pull/5591) · [Ordered SQL composition](https://github.com/hiloopai/silmaril-lean/pull/5606) · [Observation adapter](https://github.com/hiloopai/silmaril-lean/pull/5620) |
| `DateTime.NominalLeap.Label.Nominal`, `Endpoint`, `nominalElapsed`, `physicalElapsed`, `elapsed_discrepancy` | Uses normalized ordinary Gregorian UTC labels in years 0000–9999. Physical comparison needs a common signed leap history with each endpoint covered and present. The signed crossing sum relates elapsed SI seconds to nominal seconds. The C iJD helper has no history or physical time port. [Nominal leap laws and C 72 coverage](sqlite-datetime-nominal-leap.md) |
| `Numeric.Timestamp.Ticks`, `denote`, `rescale`, `toInt64` | Typed tick coordinates distinguish local readings and UTC instants. Rescaling checks exact grid alignment and int64 conversion checks range. The SQLite coordinate adds the profile-specific epoch and admission interval, so the assembly contract uses `DateTime.validIJD`. [Timestamp API](../../../Silmaril/Numeric/Timestamp/Thms.lean) · [Datetime architecture](../numerics/datetime-architecture.md) |

## Artifact and replay

The input is the [unmodified corpus amalgamation](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
from [SQLite 3.54.1, Fossil `555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76).
Use Debian trixie amd64, GCC 14.2.0-19, GNU binutils 2.44 and glibc
2.41-12+deb13u4. The driver builds with `LC_ALL=C`, `SOURCE_DATE_EPOCH=1762128000`,
`-std=gnu11 -O2 -g0 -march=x86-64 -fPIC -ffp-contract=off -fno-fast-math`,
`-fno-inline -ffunction-sections`, `-DHAVE_LOCALTIME_R=1`,
`-DSQLITE_THREADSAFE=1` and `-DSQLITE_OMIT_LOAD_EXTENSION=1`. It invokes
`gcc -c` in two directories. The retention flags give a callable helper
and a section that contains only that helper. The production inventory below
uses the separate linked corpus GCC `-O2` release.

| Bytes | SHA-256 |
| --- | --- |
| `sqlite3.c` | `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` |
| Retention `sqlite3.o` | `fbd4a51a969ab7b20867a8550782b6b23edfcfd3ab4417db426ef0ec03143fa5` |
| `validJulianDay` body | `94f63038515febacb298c814acc5712036a7ff598c7bf4fdbc4f2c139832ac2b` |
| Corpus release `libsqlite3.so` | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` |

`readelf` identifies local STT_FUNC 25 at section-relative offset 0, size
20, in executable PROGBITS section 20, `.text.validJulianDay`, file extent
`[0x3c8, 0x3dc)`. No relocation table targets this section. Three
`R_X86_64_PC32` entries refer **to** it from other sections, at offsets
`0x1e` in `.rela.text.computeYMD`, `0x141` in `.rela.text.isDate`,
and `0xd4` in `.rela.eh_frame`. The first two are call displacements with
addend −4. The third is an unwind reference with addend 0. The theorem uses
section placement as the bias, so the object offset zero carries no virtual
address assumption.

```text
0000  48 b8 ff fd 72 10 40 a6 01 00  movabs rax, 0x1a6401072fdff
000a  48 39 f8                       cmp    rax, rdi
000d  0f 93 c0                       setae  al
0010  0f b6 c0                       movzx  eax, al
0013  c3                             ret
```

```sh
lake build --wfail +Silmaril.Elf.Corpus.SqliteJulianDay.Thms sqlite-pure-propose
python3 -B tools/sqlite-pure-leaf/julian-day.py /tmp/sqlite-julian-day
```

The [driver](../../../tools/sqlite-pure-leaf/julian-day.py) checks both full
object digests, selects the symbol and relocation target using ELF metadata,
extracts the bytes and calls the untrusted candidate producer. Lean checks the
extracted body and proposed operations against the checked-in values and
replays the certificate and simulation with LeanChecker. The shared
`checkRegisters` checks every instruction through the final return. The spec
proof uses the unsigned comparison because the nonnegative maximum is below
`2^63` and every negative signed input has an unsigned representation at
least `2^63`. [Reusable checker](sqlite-pure-translation.md) ·
[Proof](../../../Silmaril/Proofs/Elf/Corpus/SqliteJulianDay.lean)

Compiler provenance and the full-file extraction witness are host-side checks.
The kernel theorem takes `Bound` as a premise, using `Formats.ELF.readObject`
and the formal section selector. It also takes the executable mapping and
return-slot premises. Source identity and the C signature are pinned by the
source/build evidence. C semantics, compiler correctness, ELF loading and
the inlined release bodies are outside the kernel theorem.
[Binding definition](../../../Silmaril/Elf/Corpus/SqliteJulianDay/Defs.lean)

## Component inventory and bag ports

The retention column gives the observed `.o` section number and symbol
length in bytes. Each has section-relative offset zero. Release addresses
refer to the pinned GCC `libsqlite3.so` above. A source operation with no
release symbol can occur inside its caller. Source numbers below are
amalgamation line numbers.

| Boundary and source | Retention ET_REL | Corpus release and effects |
| --- | --- | --- |
| iJD admission, L26239 | `validJulianDay` 20/20 | Inlined checks in `computeYMD.part.0` at `[0x182a0,0x182b6)` and `isDate` at `[0x6d67a,0x6d68d)`. They load iJD through the record and branch on failure. The retained body is the scalar `i64 → bool/int32` cut. |
| Month length and floor debt, L26065–26094 | `daysOfMonth` 15/84, `computeFloor` 16/35 | `daysOfMonth` has no release symbol. `computeFloor` at `0x1af90` contains the month logic and writes `nFloor`. The retained pure month helper branches and uses multiply/rotate forms for divisibility. |
| Civil/Julian conversion and state, L26007–26061 and L26246–26303 | `datetimeError` 725/20, `computeJD` 728/524, `computeYMD` 726/304, `computeHMS` 730/164, `computeYMD_HMS` 732/16, `clearYMD_HMS_TZ` 21/14 | `computeJD.part.0` at `0x183b0`, `computeYMD.part.0` at `0x18280`, `computeYMD_HMS` at `0x1b300`. HMS and cache invalidation have no separate release symbols. These paths read and write `DateTime`, including binary64 seconds and independent validity/provenance flags. |
| Text and numeric input, L25869–25999 and L26104–26225 | `getDigits` 826/336, `parseTimezone.constprop.0` 978/296, `parseHhMmSs` 980/385, `parseYyyyMmDd` 982/341, `setRawDateNumber` 18/62, `parseDateOrTime` 3782/227 | `getDigits` at `0x15850` and `parseHhMmSs` at `0x19d00` survive. The other named subroutines have no release symbol. These paths read NUL-terminated buffers or a binary64 value, use SQLite byte classification/decimal conversion and write the record. Explicit offset parsing uses integer offset arithmetic. The `now` and `subsec` keyword branches can reach the clock. |
| Modifier and SQL admission, L26467–26983 | `autoAdjustDate` 22/112, `parseModifier.isra.0` 3784/3099, `isDate` 3786/376 | `isDate` at `0x6d260` contains modifier logic. Reads ordered arguments via `sqlite3_value_type/double/text`, updates cache and floor state, and can reach the clock/zone and purity gates. The raw numeric/relative modifier branches use binary64, with errors and NULL observed at the SQL boundary. |
| SQL results, L26991–27556 | `juliandayFunc` 3806/72, `unixepochFunc` 3804/164, `datetimeFunc` 3792/1019, `timeFunc` 3796/617, `dateFunc` 3800/466, `strftimeFunc` 3790/1941, `timediffFunc` 3788/859 | Release symbols at `0x6ff30`, `0x6fe80`, `0x6f550`, `0x6f960`, `0x6fc90`, `0x6e9d0`, `0x6e5b0` respectively. Typed SQLite result writes, text/printf buffers and limits. `julianday` and subsecond `unixepoch` do binary64 arithmetic. Whole-second `unixepoch` integer projection is inside its SQL callback. |
| Statement clock, L26157, L27955, L94417 and L47850 | `setDateTimeToCurrent` 391/53, `sqlite3StmtCurrentTime` 389/94, `sqlite3OsCurrentTimeInt64` 336/72, `unixCurrentTimeInt64` 852/82, `unixCurrentTime` 854/51 | Statement cache and connection VFS pointer. Prefer `xCurrentTimeInt64`, fall back to `xCurrentTime` and binary64 JD conversion. In this Unix object, `.rela.text.unixCurrentTimeInt64+0xe` refers to `gettimeofday`. The release preserves `setDateTimeToCurrent` at `0x17d30` and `sqlite3OsCurrentTimeInt64` at `0x17b60`. |
| Local-time oracle and inverse, L26339–26438 and L26627–26691 | `osLocaltime` 916/71, `toLocaltime` 2830/521, `sqlite3NotPureFunc` 3780/150 | `toLocaltime` at `0x38990`. `osLocaltime` checks `sqlite3GlobalConfig` fault state and can call `xAltLocaltime` indirectly. Its ordinary branch has a `localtime_r` relocation at `.rela.text.osLocaltime+0x35`. The host callback owns TZ interpretation. `utc` iterates the forward local-time oracle in the modifier. SQL purity and callback failure can write errors. |

The enabled datetime profile's `current_date`, `current_time` and
`current_timestamp` wrappers use the same SQL evaluators with omitted
time-value. The `.o` has `cdateFunc` 3802/9, `ctimeFunc` 3798/9 and
`ctimestampFunc` 3794/9. `sqlite3RegisterDateTimeFunctions` 793/17
passes the callback table to `sqlite3InsertBuiltinFuncs` at L27639–27660.
The `SQLITE_OMIT_DATETIME_FUNCS` libc fallback and Windows/VxWorks
paths are outside this build. The dynamic `time` import seen in the whole
object is insufficient to identify a datetime edge. The clock and zone edges
above come from source and relocations in the named functions.
[Datetime source and coverage](sqlite-datetime.md) ·
[Corpus build receipt](../../../corpus/elf/sqlite/x86_64/receipt.json)

The [pinned default GCC `-O0` library](../../../corpus/variants/sqlite/3.54.1/default/x86_64/O0/unstripped/receipt.json)
also retains `validJulianDay` at `[0x114d5,0x11502)`. That body spills
the argument through a stack slot and branches with `js` and `jg`. The
sectioned `-O2` build isolates the same source helper as a register-only cut.

The minimal bag interface is an ordered scalar invocation per evaluated row,
with the following ports. A bag multiplicity can describe the SQL values
presented to the expression. Effectful invocations also need evaluation order
and statement identity to reproduce clock caching and zone replies.

| Port | Carrier and effect |
| --- | --- |
| Scalar admission/result | Function name and ordered `List SqlValue` in, typed `EvalResult` out. Carry connection limits/encoding and purity mode at the adapter. Preserve the distinction between SQL NULL, SQL errors, and a profile's unsupported case. |
| Pure range admission | `IJD` in, `Bool` out. The checked machine cut uses signed i64 in and C int out. No date-record port at this cut. |
| Internal state and buffers | At the next composition boundary, pass `DateState` with independent caches, raw seconds, timezone provenance, floor debt and flags. Source execution may read bounded C strings/argument storage and update that record and result buffers. Keep these obligations local to the relevant component. |
| Statement clock | Ordered request with statement scope and reason (omitted, now or subsec). Reply is success with nominal iJD, or failure. The adapter owns VFS dispatch, fallback and the cached nonzero reply. |
| Zone | Ordered signed whole Unix-second request (possibly remapped by SQLite), broken-down local fields or failure reply. The adapter owns the host/test implementation, and SQLite owns equivalent-year arithmetic, millisecond carry and repeated requests for the inverse. |

For another assembly slice, the retained `daysOfMonth` is the next scalar
candidate once the acyclic checker can express its branches and integer forms.
Then isolate the whole-second projection in `unixepochFunc`, which needs
explicit extraction of the admitted iJD and control-flow boundary. Full
`computeJD` or `computeYMD` additionally needs a record layout contract
and binary64 semantics.
