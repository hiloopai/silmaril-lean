# ELF C ABI `Elf64_Ehdr`

Import `Silmaril.Elf.CAbi.Header.Thms` for the exact-width `Elf64_Ehdr` model,
its defensive little-endian parser, strict Linux/GNU x86-64 profile and
proof-carrying profile views.

The model follows the C declaration and the ELF header table from the [Linux
`elf(5)` manual](https://man7.org/linux/man-pages/man5/elf.5.html). `e_ident`
has sixteen named bytes at the real `EI_*` indexes. The complete ELF64 header
occupies 64 bytes. Raw fields use `BitVec` widths matching `Elf64_Half`,
`Elf64_Word`, `Elf64_Addr` and `Elf64_Off`.

`parseLE` rejects short input and interprets all scalar fields as little endian.
Raw decoding does not validate tags. `parseStrict` then checks the magic,
`ELFCLASS64`, `ELFDATA2LSB`, both version fields, `ELFOSABI_LINUX = 3`, ABI
version zero and `EM_X86_64 = 62`. `ELFOSABI_SYSV = 0` remains a separate
constant. The four profile equivalences expose each retained raw header with
its proof of the corresponding stage.

References

- [Linux `elf(5)`](https://man7.org/linux/man-pages/man5/elf.5.html)
- [System V ABI ELF header](https://refspecs.linuxfoundation.org/elf/gabi4+/ch4.eheader.html)
- [Linux UAPI `elf.h`](https://github.com/torvalds/linux/blob/master/include/uapi/linux/elf.h)

The strict profile is intentionally narrower than whole-file ELF validity. It checks the identity and machine/profile fields while retaining arbitrary raw table offsets, counts, flags and padding. A representative 64-byte Linux x86-64 header is accepted, while the same bytes with `ELFOSABI_SYSV = 0` remain raw-readable and are rejected by `parseStrict`.

Additional typed constants include `ELFCLASSNONE`, `ELFCLASS32`, `ELFDATANONE`, `ELFDATA2MSB`, `EV_NONE`, common OSABI values, and representative machine values. The header offset and width declarations are exposed as `e_*Offset` and `e_*Size` definitions.

## Reduced representations

Import `Silmaril.Elf.CAbi.Header.Reduced.Thms` for header data that physically
stores only the fields a profile stage leaves free. Each stage fixes the fields
of the previous one and more:

| Reduced structure | Equivalence | Fields no longer stored |
| --- | --- | --- |
| `Reduced.Magic` | `magicReducedEquiv : MagicEhdr ≃ _` | `ei_mag0`–`ei_mag3` |
| `Reduced.ClassDataVersion` | `classDataVersionReducedEquiv` | `ei_class`, `ei_data`, `ei_version`, `e_version` |
| `Reduced.LinuxAbi` | `linuxAbiReducedEquiv` | `ei_osabi`, `ei_abiversion` |
| `Reduced.X86_64` | `x86_64ReducedEquiv : X86_64Ehdr ≃ _` | `e_machine` |

The structures contain no validity proofs. `Reduced.Pad` holds the seven
`e_ident` padding bytes and `Reduced.Tail` holds the remaining header fields
other than `e_machine` and `e_version`; both are kept unchanged at every stage.
Each stage has `erase : RawEhdr → _`, which drops fixed fields, `reinsert`, which
writes the stage's fixed values back into a raw header, and `toEhdr`, which pairs
that header with its profile proofs. `*.reinsert_erase` states that `erase` then
`reinsert` restores any raw header satisfying the stage's checks. The `After*`
wrappers and parsers are unchanged.
