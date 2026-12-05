# ELF64 C ABI records

This scope supplies byte-level records for the fixed C declarations used by ELF64. The public
modules are [Defs.lean](../../Silmaril/Elf/CAbi/Records/Defs.lean) and
[Thms.lean](../../Silmaril/Elf/CAbi/Records/Thms.lean). The executable examples are in
[Examples.lean](../../Silmaril/Elf/CAbi/Records/Examples.lean).

## Wire model

The codecs use little-endian fields and bounded `KBytes.readLE` reads. `Elf64_Sym`,
`Elf64_Rel`, `Elf64_Rela`, and `Elf64_Nhdr` retain the C field widths and order from the
ELF manual. `Elf64_Rel` has no addend field. `Elf64_Rela.r_addend` is an `Int64` and its
wire bits are preserved through `Int64.toUInt64` and `Int64.ofUInt64`.

`st_info` is exposed as a raw byte with nibble getters and setters. `st_other` is exposed as
a raw byte with a two-bit visibility getter and a setter that preserves the upper six bits.
The known `STB_*`, `STT_*`, and `STV_*` values have separate optional refinements. An unknown
raw value remains available to callers.

`r_info` follows the ELF64 convention `ELF64_R_SYM` in the high 32 bits and `ELF64_R_TYPE`
in the low 32 bits. Both parts are raw `UInt32` values, so processor-specific relocation codes
are retained. `tableEntry` checks table bounds, integral stride, and index before decoding.

`Elf64_Nhdr` models only the fixed 12-byte header. `NotePayload` keeps the name, descriptor, and
each alignment padding as separate byte strings. Its `WellFormed` predicate checks the declared
lengths and four-byte padding lengths. `decodeAligned4` is the bounded four-byte profile described
by elf(5). The gABI describes eight-byte alignment for ELF64 notes, so an eight-byte profile remains
an explicit follow-up. The API does not assign meaning to `n_type`, which depends on the note
namespace. The header and variable payload are intentionally separate because the manual permits
arbitrary payloads.

## Coverage

This pass covers the fixed records above and the symbol, relocation, visibility, and note layout
constants needed by those records. The ELF manual also specifies the fixed `Elf64_Phdr`,
`Elf64_Shdr`, and `Elf64_Dyn` families and their constants. They remain an inventory item for a
later C ABI records pass. Dynamic tags include `DT_NULL`, `DT_NEEDED`, `DT_PLTRELSZ`, `DT_PLTGOT`,
`DT_HASH`, `DT_STRTAB`, `DT_SYMTAB`, `DT_RELA`, `DT_RELASZ`, `DT_RELAENT`, `DT_STRSZ`, `DT_SYMENT`,
`DT_INIT`, `DT_FINI`, `DT_SONAME`, `DT_RPATH`, `DT_SYMBOLIC`, `DT_REL`, `DT_RELSZ`, `DT_RELENT`,
`DT_PLTREL`, `DT_DEBUG`, `DT_TEXTREL`, `DT_JMPREL`, `DT_BIND_NOW`, `DT_RUNPATH`, and the
processor range `DT_LOPROC` through `DT_HIPROC`. Extended numbering and 32-bit records are
follow-up work.

## Sources and checks

The field declarations, record sizes, symbol macros, relocation split, dynamic inventory, and
note padding rules are from the Linux ELF manual, sections “Symbol table”, “Relocation entries
(Rel & Rela)”, “Dynamic tags (Dyn)”, and “Notes (Nhdr)”. The generic symbol and relocation
layouts are also stated by the gABI. Numeric GNU and processor note constants are sourced from
public `<elf.h>` declarations and binutils' public ELF common header.

<https://man7.org/linux/man-pages/man5/elf.5.html>

<https://gabi.xinuos.com/elf/05-symtab.html>

<https://gabi.xinuos.com/elf/06-reloc.html>

<https://sourceware.org/git/?p=binutils-gdb.git;a=blob;f=include/elf/common.h>

Build the focused scope with the pinned toolchain.

```sh
lake build --wfail +Silmaril.Elf.CAbi.Records.Thms +Silmaril.Elf.CAbi.Records.Examples
```
