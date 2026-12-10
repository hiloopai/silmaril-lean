# ELF C table records against the certified readers

[`Silmaril.Elf.CAbi.Bridge`](../../../Silmaril/Elf/CAbi/Bridge/Thms.lean) relates the C ABI program
and section records of [elf-c-tables.md](elf-c-tables.md) to the certified record readers in
`Silmaril.Formats.ELF` and to the ELF parse `Silmaril.Elf.parse`. The bridge is additive and does
not change the C ABI, reader or parse declarations. Its proofs are in
[`Proofs/Elf/CAbi/Bridge`](../../../Silmaril/Proofs/Elf/CAbi/Bridge). It reuses the parse-to-reader
theorems `Parse.readProgramHeaders_eq`, `Parse.readSectionHeaders_eq` and `Parses.read*Headers`
from [`Elf/Parse/Thms.lean`](../../../Silmaril/Elf/Parse/Thms.lean).

## What agrees

| C ABI | certified or parsed | theorem | precondition |
|---|---|---|---|
| `Elf64_Phdr`, `Elf64_Shdr` | `ProgramHeader`, `SectionHeader` | `phdrEquiv`, `shdrEquiv` | none: field renaming, all fields raw `Nat` |
| `readLE` | `Formats.ELF.readLE` | `readLE_eq` | none |
| `readRaw` | `readProgramHeader`, `readSectionHeader` | `readRaw_eq` | none: all 8 (10) fields, same failure |
| `readStrictTable` | records at stride 56 (64) | `readStrictTable_eq` | entry size 56 (64), `offset + w * count ≤ fileSize` |
| `readStrictTable` over `bytes.size` | `Formats.ELF.readTable` | `readStrictTable_readTable` | none |
| `readStrictTable` at the header's fields | `readProgramHeaders`, `readSectionHeaders` | `readProgramHeaders_eq`, `readSectionHeaders_eq` | nonzero count, count below `PN_XNUM`/`SHN_LORESERVE`, table at offset 64 or later, `e_shstrndx < e_shnum` |
| `readStrictTable` on a parsed file | `A.phdrs`, `A.sections.map (·.header)` | `parses_phdrs`, `parses_shdrs` | `Parses F A`, `Parse.PhdrsProfile`/`ShdrsProfile`, nonzero count |
| `readRawTable` at entry size 56 (64) | `readStrictTable` | `readRawTable_eq_strict` | none |
| `ProgramType.decode`, `SectionType.decode` | the raw code | `raw_decode` | none: unknown and range codes keep their value |

The C records have no padding fields. Both sides keep every field at its declared width as a raw
natural number, so no type code, flag bit or reserved value is lost in either direction.

## What does not agree

* **Empty tables.** `readStrictTable_empty` shows that the strict C table still requires
  `e_phentsize = 56` (`e_shentsize = 64`) and `offset ≤ fileSize` when the count is zero. The
  parse and the certified readers accept an empty table with any entry size. Relocatable objects
  usually have `e_phnum = 0` and `e_phentsize = 0`, so the strict C table rejects their empty
  program table (`Tests.emptyPhdrsWithZeroEntrySize`).
* **Wide entries.** `readRawTable` accepts a larger entry size and reads each 56- or 64-byte
  prefix. The strict C table, the certified readers and the parse reject the table
  (`Tests.wideEntries`).
* **Header conditions.** The C table has no ELF header. It does not reject `PN_XNUM` or
  `SHN_LORESERVE` counts, a table overlapping the ELF header, or an out-of-range `e_shstrndx`.
  Extended numbering is unsupported on every side.
* **File size.** `readStrictTable` checks the span against its `fileSize` argument. It agrees
  with the certified reader only when that argument is the byte count.

[`Tests.lean`](../../../Silmaril/Elf/CAbi/Bridge/Tests.lean) checks a 408-byte x86-64 `ET_EXEC`
fixture ([`Fixtures.lean`](../../../Silmaril/Elf/CAbi/Bridge/Fixtures.lean)) by kernel reduction.
Its program and section tables decode identically through the strict C tables and the parse. A
section type outside every named range survives both decoders, and the two disagreements above
are shown on byte variants.

## Checks

```sh
lake build --wfail +Silmaril.Elf.CAbi.Bridge.Thms +Silmaril.Elf.CAbi.Bridge.Tests
```
