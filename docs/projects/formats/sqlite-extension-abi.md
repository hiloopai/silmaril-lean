# SQLite extension table layout

`sqlite3.h` declares the opaque tag `sqlite3_api_routines`.
`sqlite3ext.h` completes the struct and defines the function pointer typedef
`sqlite3_loadext_entry`. The [extension model](../../../Silmaril/Formats/Sqlite/ExtensionABI/Defs.lean)
uses separate type indices for the complete declarations. Importing it leaves
the [header model](sqlite-abi.md) opaque.

## Look up a slot

```lean
module
meta import Silmaril.Formats.Sqlite.ExtensionABI.Defs

open Silmaril Silmaril.SqliteABI.ExtensionABI

#eval (layoutOf V35401.sqlite3_api_routines).toPair                      -- (2232, 8)
#eval (treeIn ScalarABI.Target.i386SysV V35401.sqlite3_api_routines).layout.size -- 1116
#eval V35004.table.offset? SqliteABI.sysv "db_status64"                  -- none
#eval V35103.table.offset? SqliteABI.sysv "str_free"                     -- none
#eval V35304.table.offset? SqliteABI.sysv "str_free"                     -- some 2192
#eval V35304.table.offset? SqliteABI.sysv "incomplete"                   -- none
#eval V35401.table.offset? SqliteABI.sysv "incomplete"                   -- some 2216
#eval Stable.loadext.cType  -- int (*)(sqlite3 *, char **, const sqlite3_api_routines *)
```

The [ordered catalogue](../../../Silmaril/Formats/Sqlite/ExtensionABI/Declarations/Defs.lean)
retains C member names, return types, ordered parameter types and variadic
status. Nested callbacks, qualifiers and typedefs appear in C type notation.
`table.index? name` returns a bounded index for `table.slot`.
For an individual slot `s`, query `treeOf (SqliteABI.Object s)`.
`treeOf Stable.sqlite3_loadext_entry` retains the typedef name and prototype.

Each tree uses `SqliteABI.Atom.callback` for function pointers.
`treeIn` and `layoutIn` accept any ABI with `ABI.Aligned abi SqliteABI.Atom`,
including a SQLite profile that assigns different storage to different
signatures. The default uses Linux x86-64 System V. No byte codec is needed.

For [typed field and pointer queries](sqlite-abi.md#reflect-typed-fields-and-pointer-occurrences),
import `Silmaril.Formats.Sqlite.ExtensionABI.Reflection.Thms`.
`Table.member_type`, `member_direct` and `member_target` identify every
slot as a direct function pointer with its own signature.
`Table.reflected_placement` identifies the selected placement with the
table layout. The [examples](../../../Silmaril/Formats/Sqlite/ExtensionABI/Reflection/Examples.lean)
check release boundaries, including the absence of `incomplete` in 3.53.4
and its position at index 277 in 3.54.1.

## Release boundaries

| Extension namespace | Official archive | Stock slots | SysV byte size |
| --- | --- | ---: | ---: |
| `V35004` | [3.50.4](https://sqlite.org/2025/sqlite-amalgamation-3500400.zip) | 271 | 2168 |
| `V35103` | [3.51.3](https://sqlite.org/2026/sqlite-amalgamation-3510300.zip) | 273 | 2184 |
| `V35300` | [3.53.0](https://sqlite.org/2026/sqlite-amalgamation-3530000.zip) | 277 | 2216 |
| `V35304` | [3.53.4](https://sqlite.org/2026/sqlite-amalgamation-3530400.zip) | 277 | 2216 |
| `V35401` | [3.54.1](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip) | 279 | 2232 |

Each namespace exposes `build` with the version string, version number, source
ID and explicit defines. All five use `SQLITE_THREADSAFE=1` with other macros
at their stock values. The 3.53 extension headers are byte-identical and
share one table type. All five export one entry-point typedef.

The 271-slot prefix ends at `setlk_timeout` (byte 2160). The 3.51.3 header
labels `set_errmsg` (2168) and `db_status64` (2176) as additions in 3.51.0.
Both 3.53 headers label four additions as version 3.52.0 and later. They are
`str_truncate`
(2184), `str_free` (2192), `carray_bind` (2200) and `carray_bind_v2` (2208).
The 3.54.1 header labels `incomplete` (2216) and `result_str` (2224) as additions
in 3.54.0. It also marks seven variadic pointers with `SQLITE_CDECL`. See
`V35401.cdecl` for their names. The stock macro expands to nothing.

[Theorems](../../../Silmaril/Formats/Sqlite/ExtensionABI/Thms.lean) identify
the default and explicit ABI tree instances of each alias. Stock slots and
placement rows form prefixes for the same leaf ABI. `Table.sysvShape` proves
alignment 8 and offset `8 * i` for every zero-based slot index. These results
concern the declared objects. A slot can hold a null pointer. A running host
may supply a shorter table. The model makes no guarantee about other releases,
enabled features, calling conventions, pointee layout or safe invocation.

The prefix proofs cover only the extension table in the listed releases.
They say nothing about older FTS5 tables such as those in 3.46.1, or how
SQLite interprets private VDBE tags. For example, between 3.53.4 and
[3.54.1](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L17727-L17828),
`p4union` lost `pI64` and `pReal` while remaining eight bytes. Tags −13 and
−14 changed from `P4_REAL` and `P4_INT64` to `P4_INTARRAY` and `P4_FUNCCTX`.
Neither the union size nor a table offset determines the active arm.

## Reproduce

Use the repository Lean toolchain, Python 3, curl and Clang on Linux x86-64.
Run from the repository root.

```sh
make check CHECK_TARGETS=+Silmaril.Formats.Sqlite.ExtensionABI.Axioms
lake env leanchecker --fresh Silmaril.Formats.Sqlite.ExtensionABI.Axioms
scripts/check-sqlite-extension-abi.sh --pinned
```

The [generator](../../../scripts/sqlite-extension-declarations.py) checks
archive SHA-256 hashes and the published SHA3-256 of each amalgamation
([3.50.4](https://sqlite.org/releaselog/3_50_4.html),
[3.51.3](https://sqlite.org/releaselog/3_51_3.html),
[3.53.0](https://sqlite.org/releaselog/3_53_0.html),
[3.53.4](https://sqlite.org/releaselog/3_53_4.html),
[3.54.1](https://sqlite.org/releaselog/3_54_1.html)).
It compares the table and typedef to the copies embedded in each `sqlite3.c`,
ignoring trailing whitespace. It prints the Lean declarations from Clang's
C AST and reads explicit macro annotations from the source. Set
`SQLITE_ARCHIVES` to a directory of the five official zip files to run the
probe offline with a cached image.

The [probe](../../../scripts/check-sqlite-extension-abi.sh) compares regenerated
declarations with the checked-in catalogue. It matches Clang's entire
ordered field list against the offset assertions from the inferred Lean
trees. Both compilers check the version,
source ID, record and typedef geometry, every offset and every callback type.
For each compiler and release, separate compilations must reject the size of
the tag and use of the typedef with `sqlite3.h` alone. For each slot missing
from that release relative to 3.54.1, another compilation must reject access
to that exact member through `sqlite3ext.h`. An unrelated failure cannot satisfy
these checks. A second pass defines `SQLITE_CDECL` as
`__attribute__((ms_abi))` to detect exactly which declarations change type.
This pass tests annotation placement only.

`--pinned` compiles the assertions in Docker with the
[corpus GCC and Clang pair](../../../corpus/sqlite/equivalence/native-compilers/manifest.json).
Omit the flag to compile with host GCC and Clang. Both paths use host Clang
for regeneration. No SQLite code is linked or called.
