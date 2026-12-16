# Typed file header fields

Import `Silmaril.Elf.CAbi.Header.Reflect.Defs` or
`Silmaril.Formats.Sqlite.File.Header.Reflect.Defs` for the record shape,
field types, geometry and checked child providers. In each topic, `Reflect.Thms`
adds agreement with the existing field spans. `Reflect.Pointers` adds
pointer classifications, their agreement with the selected trees
(`PointerMeta.Full` and `FullIn`), and positive `pointerFree` proofs.

Each fixed header has a single variant. Its field index is the format's
existing `Field` type. `Field.position` and `Field.atPosition` convert
in both directions in declaration order. `CReflect.Slots` requires both
inverse laws. The `projection` theorems give the offset and width of
every named projection on all three `ScalarABI.Target` profiles.

| Record | Fields | Size | Alignment on x86-64 System V / i386 System V / Win64 |
| --- | ---: | ---: | --- |
| `Elf32_Ehdr` | 14 | 52 | 4 / 4 / 4 |
| `Elf64_Ehdr` | 14 | 64 | 8 / 4 / 8 |
| SQLite `Header.Raw` and `Header.Raw.Validated` | 23 | 100 | 1 / 1 / 1 |

The default is x86-64 System V. ELF uses unsigned scalar geometries
and a 16-byte identification array. All identification bytes survive,
including padding. The concrete type fixes the slot widths even when
the class selector is malformed. Address and offset values are integers.
Agreement of member spans does not certify byte order, a particular C
typedef spelling, host memory contents or a valid file. Continue to use
the [ELF wire API](elf-header-images.md) for encoding and prefix checks.

SQLite slots are byte arrays. The big-endian unsigned value is available
through `Raw.value`. A validated header uses its retained raw bytes even
when interpretation changes the value, as with page-size code 1. The
decoded SQLite `Header` alone does not retain every slot. It and the
width-neutral ELF `Shaped` have no single fixed header layout here.
Pointer freedom applies to declared storage. It says nothing about
references in the Lean runtime or the file contents at a stored offset.

```lean
module
import Silmaril.Elf.CAbi.Header.Reflect.Thms
import Silmaril.Formats.Sqlite.File.Header.Reflect.Pointers

open Silmaril Elf.CAbi.Header

example (h : Elf32_Ehdr) : UInt32 := h.getField .e_entry
example (h : Elf64_Ehdr) : (h.getField .e_entry : UInt64).toBitVec = h.e_entry := rfl
example (h : Formats.Sqlite.File.Header.Raw.Validated) : Vector UInt8 20 :=
  h.slot .expansion
example : PointerFree Formats.Sqlite.File.Header.Raw := Formats.Sqlite.File.Header.Raw.pointerFree
```

## Width-checked entries

The following optional topics use the same `Reflect.Defs`, `Reflect.Thms`
and `Reflect.Pointers` imports.

| Topic | Checked record | Fields | Size | Alignment on x86-64 System V / i386 System V / Win64 |
| --- | --- | ---: | ---: | --- |
| `Silmaril.Elf.CAbi.EntryHeader` | `Checked .program` | 8 | 56 | 8 / 4 / 8 |
| `Silmaril.Elf.CAbi.EntryHeader` | `Checked .sectionHeader` | 10 | 64 | 8 / 4 / 8 |
| `Silmaril.Formats.Sqlite.Wal.Header` | `Checked` | 8 | 32 | 1 / 1 / 1 |

The source types have semantic shapes only. `EntryHeader.check?` uses
each existing ELF64 field slice to check the range of the corresponding
`Nat`. `Checked.value_eq` proves that every typed projection recovers
the original number. No flags or type codes are reinterpreted.

The [WAL](https://www.sqlite.org/fileformat.html#wal_file_format) source
has seven fields, including a natural page size and a checksum pair.
`Header.check?` checks the page size against the unsigned 32-bit range.
The checked view splits the checksum into two words and uses packed
placement. `Checked.read_eq` relates every projection to the existing
big-endian reader, independently of the checksum input order.

Both `check?_raw` theorems show that the original record is retained. Their `check?_iff`
theorems concern representability only. Table extents, address validity,
WAL length and checksum admission remain separate obligations.

## Independent checks

On x86-64 Linux with GCC, Clang, `elf.h` and Python's `sqlite3`, run
`tests/formats/header-reflection/check.sh /path/to/libsqlite3.so`.
The script builds the Lean checks with warnings fatal, audits transitive
axioms, creates an ELF32 object and a SQLite database with 65536-byte
pages, and reads the database and WAL headers. It also reads the main ELF
headers and one ELF64 entry of each kind. Both compilers check C11 assertions
generated from the Lean layouts against the system header. The script
accepts a local library. For reproducible input, use the [pinned
libsqlite3.so fixture](elf-header-images.md). These external observations
are tests. The span proofs do not depend on a compiler or a sample file.

See the [ELF gABI](https://gabi.xinuos.com/elf/02-eheader.html) and
[SQLite database header](https://www.sqlite.org/fileformat.html#the_database_header).
