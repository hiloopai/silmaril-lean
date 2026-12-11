# ELF64 C ABI records

This scope supplies byte-level records for the fixed C declarations used by ELF64. The public
modules are [Defs.lean](../../../Silmaril/Elf/CAbi/Records/Defs.lean),
[Thms.lean](../../../Silmaril/Elf/CAbi/Records/Thms.lean),
[Dynamic/Defs.lean](../../../Silmaril/Elf/CAbi/Records/Dynamic/Defs.lean),
[Dynamic/Thms.lean](../../../Silmaril/Elf/CAbi/Records/Dynamic/Thms.lean) and the bridge to the
existing loader reader, [Loader/Defs.lean](../../../Silmaril/Elf/CAbi/Records/Loader/Defs.lean)
and [Loader/Thms.lean](../../../Silmaril/Elf/CAbi/Records/Loader/Thms.lean). The constants are in
[Constants.lean](../../../Silmaril/Elf/CAbi/Records/Constants.lean) and the executable examples
in [Examples.lean](../../../Silmaril/Elf/CAbi/Records/Examples.lean).

## Wire model

The codecs use little-endian fields and bounded `KBytes.readLE` reads. `Elf64_Sym`,
`Elf64_Rel`, `Elf64_Rela`, `Elf64_Nhdr` and `Elf64_Dyn` retain the C field widths and order
from the ELF manual. `Elf64_Rel` has no addend field. `Elf64_Rela.r_addend` is an `Int64` and its
wire bits are preserved through `Int64.toUInt64` and `Int64.ofUInt64`.

`st_info` is exposed as a raw byte with nibble getters and setters. `st_other` is exposed as
a raw byte with a two-bit visibility getter and a setter that preserves the upper six bits.
The known `STB_*`, `STT_*`, and `STV_*` values have separate optional refinements. An unknown
raw value remains available to callers.

`r_info` follows the ELF64 convention `ELF64_R_SYM` in the high 32 bits and `ELF64_R_TYPE`
in the low 32 bits. Both parts are raw `UInt32` values, so processor-specific relocation codes
are retained. `tableEntry` checks table bounds, integral stride, and index before decoding, and
`readTableEntry_some` states those checks for any successful read.

## Dynamic entries

`Elf64_Dyn` is 16 bytes: `d_tag : Int64` (`Elf64_Sxword`) and `d_un : UInt64`, the raw
storage of the union of `Elf64_Xword d_val` and `Elf64_Addr d_ptr`. The union is never split
into two fields. `d_val` reads the storage as an integer and `d_ptr` reads it as a `DynPtr`, an
unrelocated file address; `DynPtr.atBase` adds a load bias. `Elf64_Dyn.d_ptr_fileAddr` states
that both readings see the same bits.

The codec has these laws, for any offset of a well-formed `KBytes` buffer:

- `Elf64_Dyn.decode_of_toList`: an encoded entry anywhere in the buffer decodes at its offset;
  `decode_encode` is the special case of a bare entry.
- `Elf64_Dyn.decode_some_le` and `decode_none_of_lt`: a read succeeds only when all 16 bytes
  are in range.

Which reading applies is decided by the tag. `gabiUnionUse` follows the gABI. Tags listed in
Table 8.1 use the table: `d_val`, `d_ptr`, or ignored. Other tags from `DT_ENCODING` up use the
even/odd encoding rule. Even tags use `d_ptr`. Odd tags use `d_val` or neither, reported as
`valOrIgnored`. The rule does not apply between `DT_HIOS` and `DT_LOPROC`, and negative tags
and the unassigned tag 31 have no generic reading. `gnuUnionUse` fills the
`DT_HIOS`..`DT_LOPROC` gap with glibc's value range, address range and versioning tags. Older
processor supplements predate the encoding rule. For example, MIPS `DT_MIPS_TIME_STAMP` is even
and holds a value. A parity answer in the processor range is the gABI rule, not a psABI fact.

`DynTag` enumerates the 37 generic tags with fixed values (`DT_NULL` through `DT_RELRENT`).
`Elf64_Dyn.classify` returns `.known tag d_un` or keeps the whole entry as `.other raw`. Both
directions are lossless. `DynEntry.toRaw_classify` recovers every raw entry, and
`Elf64_Dyn.classify_known` maps a known tag back to itself with the union unchanged. The union
of an ignored-union tag such as `DT_NULL` is kept as well. `gabiValue` gives the typed reading
for known tags and `none` for others; it does not guess.

`readArray` reads `_DYNAMIC` up to `DT_NULL` with an entry bound. It follows the loader
model `Silmaril.Elf.Link.DynElf.Elf.dynFrom`, which backs `Silmaril.Elf.Parse.dynamic`. The
terminator's `d_un` is not read, and any out-of-range read fails the whole array.
`Elf64_Dyn.dynFrom_run` proves that `dynFrom`, run on a buffer, returns `readArray`'s entries
as `(tag, value)` pairs. `dynFrom_run_ast` states the same for the AST's `Silmaril.Elf.Dyn`.
The tag's natural number is its unsigned 64-bit pattern. `ofAst?` reverses `toAst` when both
numbers fit in 64 bits.

## Notes

`Elf64_Nhdr` models only the fixed 12-byte header. `NotePayload` keeps the name, descriptor, and
each alignment padding as separate byte strings, and assigns no meaning to `n_type`, which
depends on the note's namespace.

Alignment is a property of the container, not of the note bytes. Callers pass it explicitly.

- `WellFormed` and `decodeAligned4` are the original four-byte profile of elf(5). They are
  unchanged.
- `NoteAlign` is `.four` or `.eight`. `WellFormedAt` and `decodeAligned` take it as an argument
  and follow binutils' `ELF_NOTE_DESC_OFFSET` and `ELF_NOTE_NEXT_OFFSET`. Padding is measured
  from the start of the note. In the 8-byte profile, `GNU\0` therefore needs no name padding,
  because the 12-byte header and 4-byte name end at 16.
- `decodeAligned_four` and `wellFormedAt_four` prove that the four-byte instance is the
  original API. `noteNextOffset_aligned` and `decodeAligned_some` bound and align the next
  note offset.
- `NoteAlign.ofDeclared` mirrors `readelf`: a declared `sh_addralign` or `p_align` below 4 is
  read as 4, 4 and 8 are accepted, and other values are rejected.

Contexts differ. The gABI describes notes in 64-bit objects as arrays of 8-byte words with
8-byte alignment. Linux `Elf64_Nhdr` uses 4-byte words, and binutils accepts 4-byte alignment in
64-bit objects as a Linux extension. glibc's loader accepts a `PT_GNU_PROPERTY` note
(`NT_GNU_PROPERTY_TYPE_0`) only when `p_align` is 8 on ELF64 (`_dl_process_pt_gnu_property`). The gABI's 8-byte-word header is not modelled. Nothing
here infers an alignment from an object's class.

## Constants

[Constants.lean](../../../Silmaril/Elf/CAbi/Records/Constants.lean) covers every record-associated
constant that elf(5) names for these records:

- `STB_*`, `STT_*`, `STV_*`, `SHN_*`, `STN_UNDEF` and `PN_XNUM`.
- All 28 `DT_*` names in elf(5).
- The note types and `ELF_NOTE_OS_*`.

It also covers the remaining gABI 4.3 draft dynamic values:

- `DT_INIT_ARRAY` through `DT_RELRENT`, `DT_ENCODING`, `DT_SYMTABSZ` (draft only), and
  `DT_LOOS`/`DT_HIOS`.
- `DF_*`.

From glibc 2.40 `elf.h`, it adds the OS- and vendor-range tags a Linux loader reads:

- GNU value-range, address-range and versioning tags, including `DT_GNU_HASH`, `DT_VERSYM`,
  `DT_FLAGS_1`, `DT_VERNEED` and the relocation counts.
- `DF_1_*`, `DTF_1_*` and `DF_P1_*`.
- The x86-64 psABI tags `DT_X86_64_PLT`, `DT_X86_64_PLTSZ` and `DT_X86_64_PLTENT`.
- Sun `DT_AUXILIARY`/`DT_FILTER`.
- `NT_GNU_PROPERTY_TYPE_0`.

## Remaining gaps

- `Elf64_Ehdr`, `Elf64_Phdr`, `Elf64_Shdr` and their constants (`PT_*`, `SHT_*`, `SHF_*`,
  `e_ident`) belong to the header, program and section work and are not in this scope.
- Processor-specific dynamic tags other than x86-64 (MIPS, SPARC, PowerPC, AArch64 and
  others) are not enumerated.
- Typed views of GNU tags are raw constants plus `gnuUnionUse`; they are not `DynTag`
  constructors.
- Version records (`Elf64_Verdef`, `Elf64_Verneed`, `Elf64_Versym`), hash tables, `Elf64_Move`,
  `Elf64_Syminfo`, `Elf64_Chdr`, RELR bitmap decoding and GNU property payloads are not
  modelled.
- `readArray` does not check that a `PT_DYNAMIC` size is a multiple of 16; this follows
  `dynFrom`. `tableEntry` does check it.
- ELF32 and big-endian encodings are out of scope.

## Sources and checks

- Linux elf(5), sections “Symbol table”, “Relocation entries (Rel & Rela)”, “Dynamic tags
  (Dyn)” and “Notes (Nhdr)”: <https://man7.org/linux/man-pages/man5/elf.5.html>
- gABI 4.3 draft, Symbol Table, Relocation, Dynamic Section (Tables 8.1 and 8.3) and Note
  Sections: <https://gabi.xinuos.com/elf/05-symtab.html>,
  <https://gabi.xinuos.com/elf/06-reloc.html>, <https://gabi.xinuos.com/elf/08-dynamic.html>
  and <https://gabi.xinuos.com/elf/08-pheader.html>
- glibc 2.40 `elf/elf.h` and `elf/dl-load.c` (`_dl_process_pt_gnu_property`):
  <https://sourceware.org/git/?p=glibc.git;a=blob;f=elf/elf.h;hb=refs/tags/glibc-2.40>,
  <https://sourceware.org/git/?p=glibc.git;a=blob;f=elf/dl-load.c;hb=refs/tags/glibc-2.40>
- binutils 2.43 `include/elf/external.h` (`ELF_NOTE_DESC_OFFSET`, `ELF_NOTE_NEXT_OFFSET`),
  `binutils/readelf.c` (`process_notes_at`) and `include/elf/common.h`:
  <https://sourceware.org/git/?p=binutils-gdb.git;a=blob;f=include/elf/external.h;hb=refs/tags/binutils-2_43>,
  <https://sourceware.org/git/?p=binutils-gdb.git;a=blob;f=binutils/readelf.c;hb=refs/tags/binutils-2_43>

Build the focused scope with the pinned toolchain. The `Loader` modules import the loader
model, which pulls in Mathlib.

```sh
lake build --wfail +Silmaril.Elf.CAbi.Records.Thms +Silmaril.Elf.CAbi.Records.Examples \
  +Silmaril.Elf.CAbi.Records.Dynamic.Thms +Silmaril.Elf.CAbi.Records.Loader.Thms
```
