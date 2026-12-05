# SQLELF row shapes

This API records the public row contract observed in SQLELF at commit
[`b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd`](https://github.com/fzakaria/sqlelf/tree/b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd).
The source inventory is `sqlelf/elf.py` at that revision.

`Silmaril.Elf.Sqlelf.Schema` names all twelve registered tables. `sqlSchema` preserves declaration
order and emitted storage classes. Its nullable bit records whether the generator can emit SQL
NULL, and does not claim a SQLite DDL affinity or constraint. `Relations E` contains independent
projections for all non-instruction tables. `InstructionRelation E I` keeps only the mnemonic
domain abstract. The upstream specialization is `I = String`, with operands remaining text.

Rows are lists. Duplicate rows remain observable through list membership, and no row ordering or key
constraint is promised. This leaves a later relation refinement free to choose bag inclusion or set
inclusion while preserving row presence through `RowPresent`.

SQLELF registers all twelve generators unconditionally. `cacheFlag` records the `CacheFlag` that
controls whether each generator is materialized as its ordinary table. Without that flag the same
row type is available through the virtual `raw_` alias. `backend` records whether a view depends on
LIEF, Capstone, or pyelftools. Instruction rows depend on Capstone's supported architecture and
mode. DWARF generators yield no rows when the input has no DWARF information, which is distinct
from a view that was not registered.

The API is deliberately independent of the concrete ELF parser. A later adapter can map the verified
`Silmaril.Elf.File`, LIEF, or a sub-ELF representation into these rows and can state preservation for
any function `E → E'` without changing the row declarations.

## Named table wrappers

`Silmaril.Elf.Sqlelf.Tables` also exposes one distinct Lean structure for each of the twelve
registered tables (`DynamicEntriesTable I`, `HeadersTable I`, `InstructionsTable I`,
`SectionsTable I`, `StringsTable I`, `SymbolsTable I`, `RelocationsTable I`,
`VersionRequirementsTable I`, `VersionDefinitionsTable I`, `DwarfDiesTable I`,
`DwarfDiesGraphTable I`, and `DwarfDebugLinesTable I`), together with a named equivalence
`<Name>Table.rowsEquiv I` to the matching `Rows I s` type and the schema-indexed `Table I s` /
`tableRowsEquiv I s`.

The parameter `I : Type` is uniform across all twelve wrappers: it flows through to
`InstructionRow I` in `InstructionsTable I` and is phantom for the other eleven tables. Each
wrapper stores only its upstream `rows` list, preserving row shape and duplicate multiplicity.

```lean
import Silmaril.Elf.Sqlelf.Tables

open Silmaril.Elf.Sqlelf

-- Named table structure and equivalence to the dependent `Rows` type:
#check (DynamicEntriesTable.rowsEquiv String :
  DynamicEntriesTable String ≃ Rows String .dynamicEntries)

-- Custom instruction mnemonic domain flowing through `InstructionsTable`:
#check (InstructionsTable.rowsEquiv :
  ∀ (I : Type), InstructionsTable I ≃ Rows I .instructions)

-- Schema-indexed family and generic equivalence:
#check (tableRowsEquiv String :
  ∀ (s : Schema), Table String s ≃ Rows String s)
```

## `elf_sections` from the ELF parse

[`Silmaril.Elf.Sqlelf.Sections`](../../Silmaril/Elf/Sqlelf/Sections/Defs.lean) projects the
parse `Silmaril.Elf.parse` to `elf_sections` rows (`SectionsTable String`) for an explicit path.
It has three outcomes. `invalid` means the parse rejects the bytes. `unsupported` means the file
parses but the emitter's behaviour on it is not modeled. `rows` gives one row per section, in
section-table order. An empty section table gives `rows` with no rows, which is distinct from
`invalid`. Upstream yields no rows in both cases.

The model follows SQLELF's `sections_generator` and LIEF 0.17.6. `name` is the section name, and
names that are not ASCII are unsupported. `offset` and `size` are `sh_offset` and `sh_size`.
`type` is LIEF's `Section.TYPE` member name: `SHT_NULL_` for type 0, and `RELR`, `ANDROID_REL`,
`ANDROID_RELA`, `LLVM_ADDRSIG` and `ANDROID_RELR` outside the gABI names. Types LIEF does not
name, such as `0x12345` and `SHT_GNU_LIBLIST`, are unsupported. Upstream raises `AttributeError`
on them. Processor-range types are also unsupported, because LIEF names them per machine.
`content` is the file bytes of a nonempty span that lies in the file, including for `NOBITS`.
It is empty otherwise. Headers outside `Parse.ShdrsProfile` and sizes of `2 ^ 31` bytes or more
are unsupported.

[`Thms.lean`](../../Silmaril/Elf/Sqlelf/Sections/Thms.lean) proves the following.
`ofBlob_invalid_iff` shows the outcome is `invalid` exactly when the parse rejects the bytes.
`ofFile_rows` and `ofFile_rows_length` give one row per parsed section. `ofBlob_rows_cabi`
shows nonempty rows are the strict C ABI `Elf64_Shdr` table at the certified header's
`e_shoff`, `e_shentsize` and `e_shnum`, field by field, through
[the C ABI bridge](elf-c-bridge.md). Agreement with upstream is not proved.
[`Tests.lean`](../../Silmaril/Elf/Sqlelf/Sections/Tests.lean) checks it on a 408-byte fixture
and its variants. The expected rows were produced by
`pip install git+https://github.com/fzakaria/sqlelf@b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd`
(LIEF 0.17.6) and `sqlelf /fixture.elf --sql "select * from elf_sections"` on the same bytes:

| name | offset | size | type | content |
|---|---|---|---|---|
| (empty) | 0 | 0 | `SHT_NULL_` | empty |
| `.text` | 120 | 4 | `PROGBITS` | `909090C3` |
| `.shstrtab` | 124 | 22 | `STRTAB` | the 22 name bytes |
| `.bss` | 146 | 16 | `NOBITS` | the 16 file bytes at 146 |

The same run gives the following results. With `.bss` moved to offset 124, its content is the
`.shstrtab` bytes. With `.text` grown past the end of the file, its content is empty. Section
type `0x12345` and a `0xff` name byte make the query fail. A file with no section table yields
no rows.

```sh
lake build --wfail +Silmaril.Elf.Sqlelf.Sections.Thms +Silmaril.Elf.Sqlelf.Sections.Tests
```

## `elf_sections` as a SQLite table

[`Silmaril.Elf.Sqlelf.SectionsSql`](../../Silmaril/Elf/Sqlelf/SectionsSql/Defs.lean) feeds those
rows into the D2 SQLite catalog model ([D2](sqlite-relational-d2.md)). It is a separate module.
`Sections` and `Relations E` are unchanged and stay free of SQL values. The entry point is
`ofBlob sem path F`. It returns `invalid`, `unsupported`, `overflow`, or a `table`: a D2
`CheckedTable` over `schema`. `Outcome.snapshot?` gives a `Snapshot` holding exactly
`elf_sections` for a `table` and nothing otherwise. `ofRows` and `ofTable` do the same for any
row list or `SectionsTable I`, so another source can feed the table where it has rows. A source
without them supplies no table, rather than an empty one.

Upstream parity, from the same pinned run with its default `--cache-flag ALL`: SQLELF creates
`elf_sections` with `CREATE TABLE … AS SELECT * FROM raw_elf_sections` in the main schema.
`pragma table_info` reports `path`, `name`, `offset`, `size`, `type` and `content`, in that
order, each with no declared type, no `NOT NULL`, no default and no key. That is BLOB affinity,
so values are stored unchanged. It is a rowid table, and the rowids are `1, 2, …` in generator
order. `schema` is that declaration. The cells are UTF-8 `TEXT` for `path`, `name` and `type`, an
`INTEGER` for `offset` and `size`, and a `BLOB` of the same bytes for `content`. `decodeRow` reads
a row back from its cells.

SQLite integers are signed 64-bit, while `SectionRow.offset` and `size` are natural numbers. At
`2 ^ 63` or more the outcome is `overflow`, naming the first row and column. No value is
truncated and no row is dropped. Upstream behaves the same way: `.text` at `sh_offset = 2 ^ 63`
raises `OverflowError: int too big to convert` and creates no table, while `2 ^ 63 - 1` is
stored. A table of `2 ^ 63` rows or more would exhaust the rowids and is also `overflow`.
Upstream creates an empty table for invalid bytes. Here they give `invalid`, which is separate
from a file with no section table. That file gives a present table with zero rows.

[`Thms.lean`](../../Silmaril/Elf/Sqlelf/SectionsSql/Thms.lean) proves the schema facts above.
It also proves `ofRows_isOk_iff` and `ofRows_ok`: a table exists exactly when the values and
row count are in range, and its rows are the input rows one for one, in order, with rowids
`1, 2, …`. On the bytes side it proves `ofBlob_invalid_iff`, `ofBlob_unsupported_iff`,
`ofBlob_overflow_iff` and `snapshot?_eq_some_iff`. `ofBlob_snapshot` matches a snapshot's
rows to the parsed sections, and `ofBlob_rows_nil` covers the zero-row table.
`execute_pointRead`, `ofRows_lookup_some` and `ofRows_lookup_none` show that D3's
`CatalogExecutor.execute` runs `SELECT <column> FROM elf_sections WHERE rowid = ?1` on the
snapshot. [`Tests.lean`](../../Silmaril/Elf/Sqlelf/SectionsSql/Tests.lean) checks these on the
408-byte fixture and its variants, and the expected rowids and cells come from the upstream run.
`SELECT content FROM elf_sections WHERE rowid = 2` gives `X'909090C3'`, and rowid 5 gives no row.
The tests also cover a file with no section table, bad magic, the two `sh_offset` boundary
values and an unknown section type. The model is D2's logical snapshot. SQLite's file format,
the native engine, SQL text and agreement beyond the fixtures are out of scope.

```sh
lake build --wfail +Silmaril.Elf.Sqlelf.SectionsSql.Thms +Silmaril.Elf.Sqlelf.SectionsSql.Tests
```

## `elf_headers` from the ELF parse

[`Silmaril.Elf.Sqlelf.Headers`](../../Silmaril/Elf/Sqlelf/Headers/Defs.lean) projects
`Silmaril.Elf.parse` to `elf_headers` rows (`HeadersTable String`) for an explicit path. Like
`Sections`, it has three outcomes: `invalid` when the parse rejects the bytes, `unsupported` when
the file parses but its row is outside the modeled profile, and `rows` with a singleton
`HeaderRow`. Parse rejection is kept distinct from `unsupported` (upstream silently yields no rows
when LIEF cannot load a file).

The model follows SQLELF's `headers_generator` and LIEF 0.17.6 (`Header.hpp`, `Header.cpp`,
`Binary.cpp`, `Parser.tcc`). `type` is LIEF's `Header.FILE_TYPE` member name (`NONE`, `REL`,
`EXEC`, `DYN`, `CORE`), `machine` is LIEF's `ARCH` member name for the modeled architectures
(`NONE`, `I386`, `MIPS`, `PPC`, `PPC64`, `S390`, `ARM`, `X86_64`, `AARCH64`, `RISCV`,
`LOONGARCH`), `version` is `Header.identity_version.name` (`e_ident[EI_VERSION]`, not `e_version`,
which is always `"CURRENT"` for any file accepted by `Silmaril.Elf.parse`), and `entry` is
`e_entry`. File types outside `ET_NONE..ET_CORE` and unmodeled/unknown `e_machine` values are
`unsupported` (unknown values raise `AttributeError` upstream).

`is_pie` follows LIEF 0.17.6's `Binary::is_pie()` rather than `ET_DYN` alone: non-`ET_DYN` files
are `false`; `ET_DYN` files within `Parse.PhdrsProfile` and `NB_MAX_SEGMENTS` (`10000`) are `true`
if they contain a `PT_INTERP` segment, `false` if they have neither `PT_INTERP` nor `PT_DYNAMIC`,
and otherwise inspect `DF_1_PIE` (`0x08000000`) on the first `DT_FLAGS_1` (`0x6ffffffb`) entry
when `PT_DYNAMIC` is wrapped at matching file offset by a bounded `PT_LOAD` segment and
`DT_NULL`-terminated within `PT_DYNAMIC` and `NB_MAX_DYNAMIC_ENTRIES` (`1000`). Other `ET_DYN`
layouts are `unsupported`: for example, when no `PT_LOAD` wraps `PT_DYNAMIC`, LIEF 0.17.6's
fallback stream yields no dynamic entries and reports `is_pie = 0` even when `DF_1_PIE` is present.

Unlike `Silmaril.Elf.CAbi.Header.parseStrict`, the projection does not require the narrow
Linux/GNU ABI profile (`ei_osabi = 3`, `ei_abiversion = 0`, `e_version = 1`): both
`Silmaril.Elf.parse` and LIEF 0.17.6 accept `ELFOSABI_SYSV` (`0`) as well as `ELFOSABI_LINUX`
(`3`) and arbitrary `e_version`.

[`Thms.lean`](../../Silmaril/Elf/Sqlelf/Headers/Thms.lean) proves `ofBlob_invalid_iff`,
`ofFile_rows`, `ofFile_rows_length`, `readHeader_cabi`, `ofBlob_rows_cabi` (tying every
header-derived column to `Silmaril.Elf.parse`, `Silmaril.Formats.ELF.readHeader`,
`Silmaril.Elf.CAbi.Header.parseLE`, and
`Silmaril.Elf.CAbi.Adapters.elf64Ehdr.decodePrefixByteArray` under their common ELF64 LE profile),
and `ofBlob_rows_strict_x86_64` (specializing to `parseStrict` and `elf64EhdrX86_64` under the
narrower Linux/GNU x86-64 conditions). Broad LIEF equivalence is not claimed.

[`Tests.lean`](../../Silmaril/Elf/Sqlelf/Headers/Tests.lean) checks x86-64 fixtures by kernel
reduction against `sqlelf` `b6546b0` + LIEF `0.17.6` (`select type, machine, version, entry, is_pie from elf_headers`):

| fixture | upstream (`sqlelf` `b6546b0`, LIEF `0.17.6`) | Lean `ofBlob` |
|---|---|---|
| `fixture` (`ET_EXEC`, `ei_osabi = 0`) | `EXEC\|X86_64\|CURRENT\|4194424\|0` | `rows` (`isPie = false`) |
| `linuxOsAbi` (`ei_osabi = 3`) | `EXEC\|X86_64\|CURRENT\|4194424\|0` | `rows` (`isPie = false`) |
| `eVersionZero` (`e_version = 0`) | `EXEC\|X86_64\|CURRENT\|4194424\|0` | `rows` (`version = "CURRENT"`) |
| `etDynNoPie` (`ET_DYN`, `PT_LOAD` only) | `DYN\|X86_64\|CURRENT\|4194424\|0` | `rows` (`isPie = false`) |
| `etDynInterp` (`ET_DYN` + `PT_INTERP`) | `DYN\|X86_64\|CURRENT\|4194424\|1` | `rows` (`isPie = true`) |
| `etExecInterp` (`ET_EXEC` + `PT_INTERP`) | `EXEC\|X86_64\|CURRENT\|4194424\|0` | `rows` (`isPie = false`) |
| `etDynFlags1Pie` (`ET_DYN`, wrapped `PT_DYNAMIC`, `DF_1_PIE`) | `DYN\|X86_64\|CURRENT\|4096\|1` | `rows` (`isPie = true`) |
| `etDynFlags1Now` (`ET_DYN`, wrapped `PT_DYNAMIC`, `DF_1_NOW`) | `DYN\|X86_64\|CURRENT\|4096\|0` | `rows` (`isPie = false`) |
| `badMagic` (broken ELF magic) | no rows (`rc = 0`) | `invalid` |
| `unknownType` (`e_type = 0xfe00`) | `AttributeError` (`rc = 1`) | `unsupported` |
| `unknownMachine` (`e_machine = 0x1234`) | `AttributeError` (`rc = 1`) | `unsupported` |
| `etDynUnwrappedDynamic` (`ET_DYN`, unwrapped `PT_DYNAMIC`) | `DYN\|X86_64\|CURRENT\|4096\|0` | `unsupported` |

```sh
lake build --wfail +Silmaril.Elf.Sqlelf.Headers.Thms +Silmaril.Elf.Sqlelf.Headers.Tests
```

## `elf_dynamic_entries` from the ELF parse

[`Silmaril.Elf.Sqlelf.DynamicEntries`](../../Silmaril/Elf/Sqlelf/DynamicEntries/Defs.lean) projects
`Silmaril.Elf.parse` to `elf_dynamic_entries` rows (`DynamicEntriesTable String`) for an explicit
path. It keeps three outcomes distinct: `invalid` when `Silmaril.Elf.parse` rejects the bytes,
`unsupported` when the file parses but its dynamic table is outside the modeled profile, and `rows`
with a `DynamicEntriesTable String` (where a file in profile with no `PT_DYNAMIC` segment yields
valid zero rows `.rows ⟨[]⟩`, distinct from both `unsupported` and `invalid`; upstream yields no
rows for invalid files as well).

The model follows SQLELF's `dynamic_entries_generator` and LIEF 0.17.6 (`DynamicEntry.hpp`,
`DynamicEntry.cpp`, `Parser.tcc`):

* **Segment selection, not sections:** LIEF reads dynamic entries only from the first `PT_DYNAMIC`
  program header (`binary.get(Segment::TYPE::DYNAMIC)`), never from `SHT_DYNAMIC`. A file with
  `SHT_DYNAMIC` and no `PT_DYNAMIC` yields valid zero rows.
* **Bounded `PT_LOAD`-wrapped source:** headers must satisfy `Parse.PhdrsProfile` and
  `e_phnum ≤ 10000` (`NB_MAX_SEGMENTS`), and a present `PT_DYNAMIC` must satisfy
  `Headers.dynamicTableMatchesLief` (wrapped by a bounded `PT_LOAD` segment at matching file
  offset, `DT_NULL`-terminated strictly inside `PT_DYNAMIC`'s `p_filesz`, and fewer than `1000`
  non-null entries). Unwrapped `PT_DYNAMIC` (where LIEF 0.17.6's fallback stream yields `[]`) and
  unterminated `PT_DYNAMIC` (where LIEF reads past `p_filesz` into the wrapping `PT_LOAD` segment)
  are `unsupported`.
* **Order, duplicates, and emitted `DT_NULL`:** rows preserve table order and duplicate tags (such
  as multiple `DT_NEEDED` entries), stop at the first `DT_NULL`, and **include** the terminating
  `DT_NULL` row (`tag = "NULL"`) with its raw `d_un` word (even when nonzero), matching LIEF
  0.17.6's `Parser::parse_dynamic_entries`.
* **Tag spelling and scope:** all 37 generic gABI `Silmaril.Elf.CAbi.Records.DynTag` values map to
  their LIEF 0.17.6 `DynamicEntry.TAG` names (notably `DT_DEBUG` (`21`) is `"DEBUG_TAG"` and
  `DT_NULL` (`0`) is `"NULL"`), plus the 21 GNU/Android OS-specific tags (`0x60000000..0x6fffffff`)
  when `e_machine ≠ EM_IA_64` (`50`). Unknown/unassigned tags (`31`, `0x12345`, where upstream
  raises `AttributeError`), `0xffffffffffffffff`, processor-range tags (`0x70000000..0x7fffffff`,
  named per architecture), and OS-specific tags on `EM_IA_64` (shifted by `IA_64_DISC`, raising
  `AttributeError`) are `unsupported`.
* **Raw `d_un` union and signed 64-bit SQL limits:** `value` is always the raw 64-bit unsigned
  `d_un` word (`d_val` / `d_ptr.fileAddr`), with no string-table resolution even for `DT_NEEDED`,
  `DT_SONAME`, `DT_RPATH` or `DT_RUNPATH`. Downstream SQLite integers are signed 64-bit: in the
  pinned upstream run, `value = 2^63 - 1` succeeds while `value = 2^63` aborts table creation with
  `SQLITE_LOG: python integer overflow` (`rc = 1`). This module is the row-projection layer and
  keeps full 64-bit `Nat` values; actual D2 SQL encoding is out of scope.

[`Thms.lean`](../../Silmaril/Elf/Sqlelf/DynamicEntries/Thms.lean) proves `ofBlob_invalid_iff`,
`row?_eq_some`, `tagName?_dynTag`, `ofFile_rows_none_dynamic`, `ofFile_rows_cases`,
`ofBlob_rows_provenance` (tying `.rows` output to `Silmaril.Elf.parse`, certified `readHeader` and
`readProgramHeaders`, the first `PT_DYNAMIC` segment, `Headers.dynamicTableMatchesLief`, the
checked `Elf64_Dyn.readArray` bridge `Elf64_Dyn.dynFrom_run_ast`, `Elf64_Dyn.decode` for the
terminating `DT_NULL` record, and 1-to-1 `List.Forall₂` correspondence matching `value` to
`d_un`, `d_val`, and `d_ptr.fileAddr`), and `ofBlob_rows_headers_agreement` (showing that on the
`ET_DYN` intersection without `PT_INTERP` and with `PT_DYNAMIC`, `Headers.isPie?` is defined and
inspects the same `PT_DYNAMIC` segment and `A.dynamic` entries). Broad LIEF equivalence is not
claimed.

[`Tests.lean`](../../Silmaril/Elf/Sqlelf/DynamicEntries/Tests.lean) checks fixtures by kernel
reduction against `sqlelf` `b6546b0` + LIEF `0.17.6` (`select tag, value from elf_dynamic_entries`):

| fixture | upstream (`sqlelf` `b6546b0`, LIEF `0.17.6`) | Lean `ofBlob` |
|---|---|---|
| `basicDupesDebug` (dup `NEEDED`, `STRTAB`, `DEBUG`, `FLAGS_1`, `NULL`) | `NEEDED\|1`, `NEEDED\|11`, `STRTAB\|272`, `DEBUG_TAG\|256`, `FLAGS_1\|134217728`, `NULL\|0` | `rows` (exact 6 rows) |
| `nullNonzeroVal` (`STRSZ=21`, `NULL=0x1234`) | `STRSZ\|21`, `NULL\|4660` | `rows` (exact 2 rows) |
| `entriesAfterNull` (`STRSZ=21`, `NULL=0`, trailing `DEBUG`) | `STRSZ\|21`, `NULL\|0` | `rows` (exact 2 rows) |
| `onlyDtNull` (`NULL=0`) | `NULL\|0` | `rows` (1 row) |
| `twoPtDynamic` (two `PT_DYNAMIC` segments) | `STRSZ\|1`, `NULL\|0` | `rows` (first segment) |
| `fixture` (no `PT_DYNAMIC`) | no rows (`rc = 0`) | `rows` (`[]`) |
| `shtDynamicOnly` (`SHT_DYNAMIC` without `PT_DYNAMIC`) | no rows (`rc = 0`) | `rows` (`[]`) |
| `badMagic` (broken ELF magic) | no rows (`rc = 0`) | `invalid` |
| `unwrappedDynamic` (`PT_DYNAMIC` without wrapping `PT_LOAD`) | no rows (`rc = 0`) | `unsupported` |
| `noNullInPtDyn` (no `DT_NULL` inside `p_filesz`) | `STRSZ\|21`, `DEBUG_TAG\|66`, `NULL\|0` | `unsupported` |
| `unknownTag` (`0x12345`) / `unassignedTag31` (`31`) | `AttributeError` (`rc = 1`) | `unsupported` |
| `procTagX8664` (`0x70000000` on x86-64) | `X86_64_PLT\|7`, `NULL\|0` | `unsupported` |
| `ia64OsTag` (`DT_FLAGS_1` on `EM_IA_64`) | `AttributeError` (`rc = 1`) | `unsupported` |

```sh
lake build --wfail +Silmaril.Elf.Sqlelf.DynamicEntries.Thms +Silmaril.Elf.Sqlelf.DynamicEntries.Tests
```
