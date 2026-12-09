module

public import Silmaril.Elf.Sqlelf.Sections.Defs
public import Silmaril.Elf.CAbi.Bridge.Fixtures

/-! # `elf_sections` regressions

Closed by kernel reduction on `Silmaril.Elf.CAbi.Bridge.Fixtures.fixture` and byte variants. The
expected rows are the output of SQLELF `b6546b0` with LIEF 0.17.6 on the same bytes
(`docs/projects/sqlelf.md`):

* the fixture's four rows, with the null section's `SHT_NULL_` and the file bytes of `.bss`;
* `.bss` overlapping `.shstrtab`: `NOBITS` content is the file bytes of its span;
* `.text` extending past the end of the file: the row is kept, with empty content;
* no section table: no rows, distinct from `invalid` bytes;
* an unknown section type or a non-ASCII name: `unsupported` (upstream raises).
-/

namespace Silmaril.Elf.Sqlelf.Sections.Tests

open Silmaril.Elf.CAbi.Bridge.Fixtures

/-- `bs` with the `w` bytes at `o` replaced by `v`, little-endian. -/
def setLE (bs : List Nat) (o w v : Nat) : List Nat :=
  bs.take o ++ le v w ++ bs.drop (o + w)

/-- The `elf_sections` rows of a byte list at `/fixture.elf`. -/
def rowsOf (bs : List Nat) : Option (List SectionRow) := (ofBlob "/fixture.elf" (Silmaril.Elf.CAbi.Bridge.Fixtures.blob bs)).rows?

/-- The outcome of a byte list as a tag: 0 invalid, 1 unsupported, 2 rows. -/
def tagOf (bs : List Nat) : Nat :=
  match ofBlob "/fixture.elf" (Silmaril.Elf.CAbi.Bridge.Fixtures.blob bs) with
  | .invalid => 0
  | .unsupported => 1
  | .rows _ => 2

/-- The `.shstrtab` bytes as a blob. -/
def shstrtabBlob : ByteArray := ⟨(shstrtab.map Nat.toUInt8).toArray⟩

/-! ## The fixture: upstream's four rows -/

example : rowsOf fixture = some
    [⟨"/fixture.elf", "", 0, 0, "SHT_NULL_", ByteArray.empty⟩,
     ⟨"/fixture.elf", ".text", 120, 4, "PROGBITS", ⟨#[0x90, 0x90, 0x90, 0xc3]⟩⟩,
     ⟨"/fixture.elf", ".shstrtab", 124, 22, "STRTAB", shstrtabBlob⟩,
     ⟨"/fixture.elf", ".bss", 146, 16, "NOBITS", ⟨(List.replicate 16 (0 : UInt8)).toArray⟩⟩] := by
  decide +kernel

/-! ## `NOBITS` content is the file span -/

/-- `.bss` at `sh_offset = 124`. -/
def bssOverlap : List Nat := setLE fixture (152 + 3 * 64 + 24) 8 124

example : ((rowsOf bssOverlap).map fun rs => rs.map (·.content)).bind (·[3]?) =
    some ⟨((shstrtab.take 16).map Nat.toUInt8).toArray⟩ := by
  decide +kernel

/-! ## A span past the end of the file: the row stays, the content is empty -/

/-- `.text` with `sh_size = 100000`. -/
def textFar : List Nat := setLE fixture (152 + 64 + 32) 8 100000

example : ((rowsOf textFar).map fun rs => rs.map fun r => (r.name, r.size, r.content.size)) =
    some [("", 0, 0), (".text", 100000, 0), (".shstrtab", 22, 22), (".bss", 16, 16)] := by
  decide +kernel

/-! ## Empty, invalid and unsupported are distinct -/

/-- No section table: `e_shoff = 0`, `e_shnum = 0`, `e_shstrndx = 0`. -/
def noSections : List Nat := setLE (setLE (setLE fixture 40 8 0) 60 2 0) 62 2 0

example : rowsOf noSections = some [] := by decide +kernel

/-- A broken ELF magic number. -/
def badMagic : List Nat := setLE fixture 1 3 0x5a5958

example : tagOf badMagic = 0 := by decide +kernel

/-- `.bss` with section type `0x12345`. -/
example : tagOf (fixtureWith 0x12345 64 56 1) = 1 := by decide +kernel

/-- `.bss` with `SHT_GNU_LIBLIST`, which LIEF does not name. -/
example : tagOf (fixtureWith 0x6ffffff7 64 56 1) = 1 := by decide +kernel

/-- `.bss` renamed with a non-ASCII byte. -/
example : tagOf (setLE fixture 143 1 0xff) = 1 := by decide +kernel

/-- Named LIEF types outside the gABI range keep their LIEF names. -/
example : (typeName? 19, typeName? 0x6fff4c03, typeName? 0x6fffffff, typeName? 0x70000001) =
    (some "RELR", some "LLVM_ADDRSIG", some "GNU_VERSYM", none) := by
  decide +kernel

end Silmaril.Elf.Sqlelf.Sections.Tests
