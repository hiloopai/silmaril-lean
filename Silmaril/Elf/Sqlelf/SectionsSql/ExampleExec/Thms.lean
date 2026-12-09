module

public import Silmaril.Elf.Sqlelf.SectionsSql.ExampleExec.Defs

/-! # `elf_sections` of `examples/project-formats/example-exec.elf`: the rows, checked

Concrete claims about this one file, at the path `ExampleExec.path`, closed by the kernel
(`decide +kernel`, standard axioms only):

* `elf_sections_summary`: SQLELF's `elf_sections` for this file is a present table with exactly
  four rows, rowids `1` to `4`, in order. It is not `invalid`, `unsupported` or `overflow`.
* `elf_sections_row_1` to `elf_sections_row_4`: the cells of each row, in the column order
  `path`, `name`, `offset`, `size`, `type`, `content`.

`Claims.Thms` gives these statements their meaning. A row claim gives a section of the parse of
these bytes whose `elf_sections` row the cells encode (`cellsAt?_eq_some_section`).
`sqlelf-pages` reads these statements to mark the explorer's rows (`docs/projects/sqlelf.md`).

NOT CLAIMED. Agreement with an upstream SQLELF run on this file is not proved. No other SQLELF
table is modeled here, so the other tables of this file are absent, not empty.
-/

@[expose] public section
namespace Silmaril.Elf.Sqlelf.SectionsSql.ExampleExec

open Silmaril.Elf.Sqlelf.SectionsSql (text)
open Silmaril.Elf.Sqlelf.SectionsSql.Claims

/-- A present table with exactly four rows, rowids `1` to `4`. -/
theorem elf_sections_summary : summary path F = .table [some 1, some 2, some 3, some 4] := by
  decide +kernel

/-- Row 1: the null section header. -/
theorem elf_sections_row_1 : cellsAt? path F 1 = some
    [text "examples/project-formats/example-exec.elf", text "", .integer 0, .integer 0,
      text "SHT_NULL_",
      .blob ⟨#[]⟩] := by
  decide +kernel

/-- Row 2: `.note.gnu.property`, the GNU property note. -/
theorem elf_sections_row_2 : cellsAt? path F 2 = some
    [text "examples/project-formats/example-exec.elf", text ".note.gnu.property", .integer 288, .integer 32,
      text "NOTE",
      .blob ⟨#[0x04, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00,
        0x47, 0x4e, 0x55, 0x00, 0x02, 0x00, 0x00, 0xc0, 0x04, 0x00, 0x00, 0x00,
        0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]⟩] := by
  decide +kernel

/-- Row 3: `.text`, the 14 code bytes of `_start`. -/
theorem elf_sections_row_3 : cellsAt? path F 3 = some
    [text "examples/project-formats/example-exec.elf", text ".text", .integer 320, .integer 14,
      text "PROGBITS",
      .blob ⟨#[0xf3, 0x0f, 0x1e, 0xfa, 0xb8, 0x3c, 0x00, 0x00, 0x00, 0x31, 0xff, 0x0f,
        0x05, 0xc3]⟩] := by
  decide +kernel

/-- Row 4: `.shstrtab`: the section name strings. -/
theorem elf_sections_row_4 : cellsAt? path F 4 = some
    [text "examples/project-formats/example-exec.elf", text ".shstrtab", .integer 334, .integer 36,
      text "STRTAB",
      .blob ⟨#[0x00, 0x2e, 0x73, 0x68, 0x73, 0x74, 0x72, 0x74, 0x61, 0x62, 0x00, 0x2e,
        0x6e, 0x6f, 0x74, 0x65, 0x2e, 0x67, 0x6e, 0x75, 0x2e, 0x70, 0x72, 0x6f,
        0x70, 0x65, 0x72, 0x74, 0x79, 0x00, 0x2e, 0x74, 0x65, 0x78, 0x74, 0x00]⟩] := by
  decide +kernel

end Silmaril.Elf.Sqlelf.SectionsSql.ExampleExec
