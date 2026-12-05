module

public import Silmaril.Elf.CAbi.Bridge.Thms
public import Silmaril.Elf.CAbi.Bridge.Fixtures

/-! # C ABI bridge regressions

Closed by kernel reduction on `Fixtures.fixture` and its variants:

* the strict C program and section tables of the fixture are the parse's headers, renamed, and
  the typed views classify them as `PT_LOAD` and `NULL`/`PROGBITS`/`STRTAB`/`NOBITS`;
* an unknown section type survives both the C decoder and the parse;
* `emptyPhdrsWithZeroEntrySize`: no program headers and `e_phentsize = 0`, as in a typical
  relocatable object. The parse and the certified reader accept it; the strict C table rejects it;
* `wideEntries`: `e_phentsize = 64`. The raw C table reads the 56-byte prefix; the strict C
  table, the certified reader and the parse reject it.
-/

namespace Silmaril.Elf.CAbi.Bridge.Tests

open Silmaril.Elf (parse)
open Silmaril.Elf.CAbi.Bridge.Fixtures
open Silmaril.Elf.CAbi.Bridge.Program (ofProgramHeader)
open Silmaril.Elf.CAbi.Bridge.Section (ofSectionHeader)
open Silmaril.Formats.ELF (readHeader readProgramHeaders)

example : fixture.length = 408 := by decide +kernel

/-! ## The fixture: every field agrees -/

example : ((parse (blob fixture)).map fun A => A.phdrs.map ofProgramHeader) =
    Program.readStrictTable (blob fixture).bytes (blob fixture).bytes.size 64 56 1 := by
  decide +kernel

example : Program.readStrictTable (blob fixture).bytes (blob fixture).bytes.size 64 56 1 =
    some [⟨1, 5, 0, 0x400000, 0x400000, 145, 145, 0x1000⟩] := by
  decide +kernel

example : ((parse (blob fixture)).map fun A => A.sections.map fun s => ofSectionHeader s.header) =
    Section.readStrictTable (blob fixture).bytes (blob fixture).bytes.size 152 64 4 := by
  decide +kernel

example : ((Section.readStrictTable (blob fixture).bytes (blob fixture).bytes.size 152 64 4).map
    fun shs => shs.map fun s => (s.sh_name, CAbi.Section.SectionType.decode s.sh_type,
      s.sh_offset, s.sh_size)) =
    some [(0, .null, 0, 0), (1, .progbits, 120, 4), (7, .strtab, 124, 22),
      (17, .nobits, 146, 16)] := by
  decide +kernel

example : ((Program.readStrictTable (blob fixture).bytes (blob fixture).bytes.size 64 56 1).map
    fun phs => phs.map fun p => (CAbi.Program.ProgramType.decode p.p_type,
      (CAbi.Program.Flags.mk p.p_flags).readable, (CAbi.Program.Flags.mk p.p_flags).executable,
      (CAbi.Program.Flags.mk p.p_flags).writable)) =
    some [(.load, true, true, false)] := by
  decide +kernel

/-! ## An unknown section type is kept -/

/-- `.bss` with section type `0x12345`, outside every named range. -/
def unknownType : List Nat := fixtureWith 0x12345 64 56 1

example : ((parse (blob unknownType)).map fun A => A.sections.map (·.header.kind)) =
    some [0, 1, 3, 0x12345] := by
  decide +kernel

example : ((Section.readStrictTable (blob unknownType).bytes (blob unknownType).bytes.size 152 64
    4).map fun shs => shs.map fun s => CAbi.Section.SectionType.decode s.sh_type) =
    some [.null, .progbits, .strtab, .unknown 0x12345] := by
  decide +kernel

/-! ## Disagreement: an empty program table with `e_phentsize = 0` -/

/-- `e_phoff = 0`, `e_phentsize = 0`, `e_phnum = 0`. -/
def emptyPhdrsWithZeroEntrySize : List Nat := fixtureWith 8 0 0 0

example : ((parse (blob emptyPhdrsWithZeroEntrySize)).map (·.phdrs)) = some [] := by
  decide +kernel

example : ((readHeader (blob emptyPhdrsWithZeroEntrySize).bytes).bind fun h =>
    readProgramHeaders (blob emptyPhdrsWithZeroEntrySize).bytes h) = some [] := by
  decide +kernel

example : Program.readStrictTable (blob emptyPhdrsWithZeroEntrySize).bytes
    (blob emptyPhdrsWithZeroEntrySize).bytes.size 0 0 0 = none := by
  decide +kernel

/-! ## Rejection: entries wider than `Elf64_Phdr` -/

/-- `e_phentsize = 64`, one entry. -/
def wideEntries : List Nat := fixtureWith 8 64 64 1

example : parse (blob wideEntries) = none := by decide +kernel

example : ((readHeader (blob wideEntries).bytes).bind fun h =>
    readProgramHeaders (blob wideEntries).bytes h) = none := by
  decide +kernel

example : Program.readStrictTable (blob wideEntries).bytes (blob wideEntries).bytes.size 64 64 1 =
    none := by
  decide +kernel

example : Program.readRawTable (blob wideEntries).bytes 64 64 1 =
    some [⟨1, 5, 0, 0x400000, 0x400000, 145, 145, 0x1000⟩] := by
  decide +kernel

end Silmaril.Elf.CAbi.Bridge.Tests
