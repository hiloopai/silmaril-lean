module

public import Silmaril.Elf.CAbi.Program.Defs
public import Silmaril.Elf.CAbi.Section.Defs
public import Silmaril.Formats.ELF.Reader

/-! # The C ABI table records against the certified ELF records

`Silmaril.Elf.CAbi.Program.Elf64_Phdr` and `Silmaril.Elf.CAbi.Section.Elf64_Shdr` carry the C
field names of `elf(5)`. The certified readers of `Silmaril.Formats.ELF` (and the parse
specification `Silmaril.Elf.read`, through `Parse.readProgramHeaders_eq`) carry the same fields
under descriptive names in `ProgramHeader` and `SectionHeader`. This module only renames fields.
Both sides hold every field as a raw `Nat` at its declared width, so the renaming is a bijection
(`Bridge.phdrEquiv`, `Bridge.shdrEquiv` in `Thms`): no type code, flag bit or padding is lost.

The table profiles differ, and `Thms` states each difference:

* `Program.readStrictTable` takes the file size as an argument; the certified reader uses the
  byte count. The two span checks agree (`Bridge.Program.tableFits_iff`);
* the strict C profile checks `e_phentsize = 56` (`e_shentsize = 64`) even for an empty table.
  The certified reader and the parse ignore the entry size of an empty table, and relocatable
  objects commonly have `e_phentsize = 0`;
* the certified reader also rejects `PN_XNUM` and `SHN_LORESERVE` escapes, a table overlapping
  the ELF header, and an `e_shstrndx` outside the section table. The C table profile has no
  ELF header, so it does not check these conditions (`Parse.PhdrsProfile`, `Parse.ShdrsProfile`);
* `readRawTable` accepts a wider entry and reads only its 56- or 64-byte prefix. The certified
  reader rejects such a table.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Bridge

open Silmaril.Formats.ELF (ProgramHeader SectionHeader)

namespace Program
open Silmaril.Elf.CAbi.Program

/-- `Elf64_Phdr` under the certified field names. -/
def toProgramHeader (p : Elf64_Phdr) : ProgramHeader :=
  ⟨p.p_type, p.p_flags, p.p_offset, p.p_vaddr, p.p_paddr, p.p_filesz, p.p_memsz, p.p_align⟩

/-- A certified program header under the C field names. -/
def ofProgramHeader (h : ProgramHeader) : Elf64_Phdr :=
  ⟨h.kind, h.flags, h.offset, h.virtualAddress, h.physicalAddress, h.fileSize, h.memorySize,
    h.alignment⟩

end Program

namespace Section
open Silmaril.Elf.CAbi.Section

/-- `Elf64_Shdr` under the certified field names. -/
def toSectionHeader (s : Elf64_Shdr) : SectionHeader :=
  ⟨s.sh_name, s.sh_type, s.sh_flags, s.sh_addr, s.sh_offset, s.sh_size, s.sh_link, s.sh_info,
    s.sh_addralign, s.sh_entsize⟩

/-- A certified section header under the C field names. -/
def ofSectionHeader (h : SectionHeader) : Elf64_Shdr :=
  ⟨h.name, h.kind, h.flags, h.address, h.offset, h.size, h.link, h.info, h.alignment,
    h.entrySize⟩

end Section

end Silmaril.Elf.CAbi.Bridge
