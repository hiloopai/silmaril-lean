# ELF C tables

This slice models the ELF64 program and section table records from the C declarations in the Linux `elf(5)` reference. The public Lean modules are [Program/Defs.lean](../../../Silmaril/Elf/CAbi/Program/Defs.lean), [Program/Thms.lean](../../../Silmaril/Elf/CAbi/Program/Thms.lean), [Section/Defs.lean](../../../Silmaril/Elf/CAbi/Section/Defs.lean), and [Section/Thms.lean](../../../Silmaril/Elf/CAbi/Section/Thms.lean).

`Elf64_Phdr` has the ELF64 order `p_type`, `p_flags`, `p_offset`, `p_vaddr`, `p_paddr`, `p_filesz`, `p_memsz`, `p_align`. The 56-byte record keeps file offsets and virtual or physical addresses in separate fields. `Elf64_Shdr` has the 64-byte order `sh_name`, `sh_type`, `sh_flags`, `sh_addr`, `sh_offset`, `sh_size`, `sh_link`, `sh_info`, `sh_addralign`, `sh_entsize`. All fields are raw natural numbers after bounded little-endian decoding, so unknown tags and flag bits survive a parse.

The raw record readers consume exactly one fixed record. The strict table readers require `e_phentsize = 56` or `e_shentsize = 64`, check `offset ≤ fileSize`, and check the count with division before computing each entry offset. A larger entry size is rejected explicitly. The table profile handles the table prefix and count supplied by the caller. It does not validate ELF header extended numbering, segment ordering, load congruence, section contents, or loader policy. `SHT_NOBITS` retains its conceptual `sh_offset` and `sh_size` without manufacturing file bytes.

Program and section type decoders classify named values, OS and processor ranges, and application ranges while retaining the original raw value. Program and section flag records retain all bits. Their getters and setters expose the standard executable, writable, readable, allocated, and processor-mask bits while preserving unrelated bits. The theorem modules check the named constants and prove the flag setter/getter laws.

The record layout and constants are grounded in [Linux `elf(5)`](https://man7.org/linux/man-pages/man5/elf.5.html) and the [System V gABI ELF header](https://refspecs.linuxfoundation.org/elf/gabi4+/ch4.eheader.html), [program header](https://refspecs.linuxfoundation.org/elf/gabi4+/ch5.pheader.html), and [section header](https://refspecs.linuxfoundation.org/elf/gabi4+/ch4.sheader.html) specifications.

## Verification

```sh
export PATH=/root/.elan/bin:$PATH
lake build --wfail +Silmaril.Elf.CAbi.Program.Thms +Silmaril.Elf.CAbi.Section.Thms
```
