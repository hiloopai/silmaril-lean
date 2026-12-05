module

public import Silmaril.Elf.Sqlelf.Sections.Defs
public import Silmaril.Elf.CAbi.Bridge.Thms
public import Mathlib.Data.List.Forall2
import Silmaril.Proofs.Elf.Sqlelf.Sections.Basic

/-! # SQLELF `elf_sections` from the ELF parse: what the rows are

PROVED (standard axioms):

* `ofBlob_invalid_iff`: the outcome is `invalid` exactly when the parse rejects the bytes, so
  `invalid` is never confused with `unsupported` or an empty table;
* `ofFile_rows`: the rows correspond one to one, in order, with the parsed sections
  (`Forall₂`), and each row is that section's `row?`. No row is added or dropped
  (`ofFile_rows_length`);
* `row?_eq_some`: a row carries the explicit path, the section's ASCII name, `sh_offset`,
  `sh_size`, the LIEF name of `sh_type` and LIEF's content of the span;
* `ofBlob_rows_cabi`: a nonempty `rows` outcome determines the C ABI view. The certified ELF
  header and the strict `Elf64_Shdr` table at its `e_shoff`, `e_shentsize` and `e_shnum` decode,
  and each row's `offset`, `size`, `type` and `content` come from the matching `Elf64_Shdr`
  (through `Silmaril.Elf.CAbi.Bridge.Section.parses_shdrs`).

NOT CLAIMED. Agreement with SQLELF is checked on the fixtures of `Tests` against the pinned
upstream run, not proved. LIEF may reject a file that the parse accepts, in which case upstream
emits nothing.
-/

@[expose] public section
namespace Silmaril.Elf.Sqlelf.Sections

open Silmaril.Elf (Parses File Section parse)
open Silmaril.Elf.CAbi.Bridge.Section (toSectionHeader)
open Silmaril.Formats.ELF (readHeader)
open Silmaril.X86.Link (Blob)

/-- `invalid` means exactly that the parse rejects the bytes. -/
theorem ofBlob_invalid_iff (path : String) (F : Blob) :
    ofBlob path F = .invalid ↔ parse F = none :=
  Proofs.Elf.Sqlelf.Sections.ofBlob_invalid_iff path F

/-- The fields of a row. -/
theorem row?_eq_some {path : String} {bytes : Silmaril.Formats.ELF.Bytes} {s : Section}
    {r : SectionRow} (h : row? path bytes s = some r) :
    r.path = path ∧ asciiName? s.name = some r.name ∧ r.offset = s.header.offset ∧
      r.size = s.header.size ∧ typeName? s.header.kind = some r.type ∧
      r.content = content bytes s.header :=
  Proofs.Elf.Sqlelf.Sections.row?_eq_some h

/-- The rows of a file are its sections' rows, one each, in order. -/
theorem ofFile_rows {path : String} {bytes : Silmaril.Formats.ELF.Bytes} {A : File}
    {t : SectionsTable String} (h : ofFile path bytes A = .rows t) :
    Parse.ShdrsProfile A.header ∧
      List.Forall₂ (fun r s => row? path bytes s = some r) t.rows A.sections :=
  Proofs.Elf.Sqlelf.Sections.ofFile_rows h

/-- No row is added or dropped. -/
theorem ofFile_rows_length {path : String} {bytes : Silmaril.Formats.ELF.Bytes} {A : File}
    {t : SectionsTable String} (h : ofFile path bytes A = .rows t) :
    t.rows.length = A.sections.length :=
  (ofFile_rows h).2.length_eq

/-- A `rows` outcome comes from a parse of the file. -/
theorem ofBlob_rows {path : String} {F : Blob} {t : SectionsTable String}
    (h : ofBlob path F = .rows t) : ∃ A, Parses F A ∧ ofFile path F.bytes A = .rows t :=
  Proofs.Elf.Sqlelf.Sections.ofBlob_rows h

/-- Nonempty rows are the strict C ABI section table of the file, row by row. -/
theorem ofBlob_rows_cabi {path : String} {F : Blob} {t : SectionsTable String}
    (h : ofBlob path F = .rows t) (hne : t.rows ≠ []) :
    ∃ hd cs, readHeader F.bytes = some hd ∧
      Silmaril.Elf.CAbi.Section.readStrictTable F.bytes F.bytes.size hd.sectionOffset
        hd.sectionEntrySize hd.sectionCount = some cs ∧
      List.Forall₂ (fun r c => r.path = path ∧ r.offset = c.sh_offset ∧ r.size = c.sh_size ∧
        typeName? c.sh_type = some r.type ∧ r.content = content F.bytes (toSectionHeader c))
        t.rows cs :=
  Proofs.Elf.Sqlelf.Sections.ofBlob_rows_cabi h hne

end Silmaril.Elf.Sqlelf.Sections
