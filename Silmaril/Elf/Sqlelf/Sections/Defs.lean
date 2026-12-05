module

public import Silmaril.Elf.Sqlelf.Tables
public import Silmaril.Elf.Parse.Defs
public import Silmaril.Elf.CAbi.Section.Defs
public import Silmaril.Formats.ELF.Reader

/-! # SQLELF `elf_sections` from the ELF parse

SQLELF at the pinned revision (`sqlelf.md`) emits one `elf_sections` row per entry of LIEF
0.17.6's `binary.sections`: `path`, `name`, `offset`, `size`, `type` and `content`, from
`section.name`, `section.offset` (`sh_offset`), `section.size` (`sh_size`),
`section.type.name` and `bytes(section.content)`. This module computes those rows from the parse
`Silmaril.Elf.parse` for an explicit path. It is a projection of the verified AST, not a model
of LIEF, so it returns rows only when the emitter's behaviour on the file is pinned down:

* `invalid`: the parse rejects the bytes. Upstream yields no rows for a file LIEF cannot load,
  which is indistinguishable there from an empty section table; here they are separate;
* `unsupported`: the parse accepts the file but the rows are not modeled. This covers a header
  outside `Parse.ShdrsProfile` (for example extended numbering), a section type with no LIEF
  `Section.TYPE` member below the processor range (upstream raises `AttributeError`, and
  processor types are named per machine), a name that is not ASCII (upstream decodes UTF-8 and
  can raise), and a size of `2 ^ 31` bytes or more (LIEF truncates such reads);
* `rows`: one row per section, in section-table order, with no row added or dropped. An empty
  section table gives no rows.

The content follows LIEF's section parser and `Section::content`. It is empty when `sh_size = 0`.
Otherwise it is the `sh_size` file bytes at `sh_offset` when that span lies within the file,
including for `SHT_NOBITS`, and empty when it does not.

Sources: <https://github.com/fzakaria/sqlelf/blob/b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd/sqlelf/elf.py>,
<https://github.com/lief-project/LIEF/blob/0.17.6/include/LIEF/ELF/Section.hpp>,
<https://github.com/lief-project/LIEF/blob/0.17.6/src/ELF/Parser.tcc>,
<https://github.com/lief-project/LIEF/blob/0.17.6/src/ELF/Section.cpp>.
-/

@[expose] public section
namespace Silmaril.Elf.Sqlelf.Sections

open Silmaril.Formats.ELF (SectionHeader NameBytes)
open Silmaril.Elf.CAbi.Section (SectionType)
open Silmaril.X86.Link (Blob)

/-- The LIEF 0.17.6 `Section.TYPE` member name of a section type, through the C ABI
classification. `none` when LIEF has no member for the value or names it per machine. -/
def typeName? (raw : Nat) : Option String :=
  match SectionType.decode raw with
  | .null => some "SHT_NULL_"
  | .progbits => some "PROGBITS"
  | .symtab => some "SYMTAB"
  | .strtab => some "STRTAB"
  | .rela => some "RELA"
  | .hash => some "HASH"
  | .dynamic => some "DYNAMIC"
  | .note => some "NOTE"
  | .nobits => some "NOBITS"
  | .rel => some "REL"
  | .shlib => some "SHLIB"
  | .dynsym => some "DYNSYM"
  | .initArray => some "INIT_ARRAY"
  | .finiArray => some "FINI_ARRAY"
  | .preinitArray => some "PREINIT_ARRAY"
  | .group => some "GROUP"
  | .symtabShndx => some "SYMTAB_SHNDX"
  | .gnuAttributes => some "GNU_ATTRIBUTES"
  | .gnuHash => some "GNU_HASH"
  | .gnuVerdef => some "GNU_VERDEF"
  | .gnuVerneed => some "GNU_VERNEED"
  | .gnuVersym => some "GNU_VERSYM"
  | .gnuLiblist | .checksum => none
  | .unknown raw => if raw = 19 then some "RELR" else none
  | .osSpecific raw =>
    if raw = 0x60000001 then some "ANDROID_REL"
    else if raw = 0x60000002 then some "ANDROID_RELA"
    else if raw = 0x6fff4c03 then some "LLVM_ADDRSIG"
    else if raw = 0x6fffff00 then some "ANDROID_RELR"
    else none
  | .processorSpecific _ | .applicationSpecific _ => none

/-- A section name as text, when every byte is ASCII. -/
def asciiName? (name : NameBytes) : Option String :=
  if name.all (·.toNat < 128) then some (String.ofList (name.map fun b => Char.ofNat b.toNat))
  else none

/-- File bytes as a SQL blob. -/
def toByteArray (bytes : Silmaril.Formats.ELF.Bytes) : ByteArray :=
  ⟨bytes.map fun b => b.toNat.toUInt8⟩

/-- LIEF's section content: the file bytes of the section span when it lies in the file. -/
def content (bytes : Silmaril.Formats.ELF.Bytes) (sh : SectionHeader) : ByteArray :=
  if sh.size ≠ 0 ∧ sh.offset + sh.size ≤ bytes.size then
    toByteArray ⟨(bytes.toList.drop sh.offset).take sh.size⟩
  else ByteArray.empty

/-- The row of one parsed section, when it is in the modeled profile. -/
def row? (path : String) (bytes : Silmaril.Formats.ELF.Bytes) (s : Section) :
    Option SectionRow := do
  let name ← asciiName? s.name
  let type ← typeName? s.header.kind
  guard (s.header.size < 2 ^ 31)
  pure ⟨path, name, s.header.offset, s.header.size, type, content bytes s.header⟩

/-- What the projection says about a file. -/
inductive Outcome where
  /-- The parse rejects the bytes. -/
  | invalid
  /-- The file parses, but its rows are outside the modeled profile. -/
  | unsupported
  /-- The rows of `elf_sections` for the file. -/
  | rows (table : SectionsTable String)

/-- The rows, if any. -/
def Outcome.rows? : Outcome → Option (Rows String .sections)
  | .rows t => some t.rows
  | _ => none

/-- `elf_sections` of a parsed file with path `path` and bytes `bytes`. -/
def ofFile (path : String) (bytes : Silmaril.Formats.ELF.Bytes) (A : File) : Outcome :=
  if Parse.ShdrsProfile A.header then
    match A.sections.mapM (row? path bytes) with
    | some rs => .rows ⟨rs⟩
    | none => .unsupported
  else .unsupported

/-- `elf_sections` of the file `F` at path `path`. -/
def ofBlob (path : String) (F : Blob) : Outcome :=
  match parse F with
  | none => .invalid
  | some A => ofFile path F.bytes A

end Silmaril.Elf.Sqlelf.Sections
