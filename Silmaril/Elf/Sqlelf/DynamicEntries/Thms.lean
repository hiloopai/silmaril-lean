module

public import Silmaril.Elf.Sqlelf.DynamicEntries.Defs
public import Silmaril.Elf.Parse.Thms
public import Silmaril.Elf.CAbi.Records.Loader.Thms
public import Mathlib.Data.List.Forall2
import Silmaril.Proofs.Elf.Sqlelf.DynamicEntries.Basic

/-! # SQLELF `elf_dynamic_entries` from the ELF parse: what the rows are

PROVED (standard axioms):

* `ofBlob_invalid_iff`: the outcome is `invalid` exactly when the parse rejects the bytes, so
  `invalid` is never confused with `unsupported` or valid zero rows;
* `row?_eq_some`, `tagName?_dynTag`: every projected row carries the explicit path, the modeled
  LIEF 0.17.6 tag name (`"DEBUG_TAG"` for `DT_DEBUG`, `"NULL"` for `DT_NULL`), and the raw 64-bit
  `d_un` value; every generic gABI `DynTag` maps cleanly to its LIEF name independent of `e_machine`;
* `ofFile_rows_none_dynamic`: a file in profile with no `PT_DYNAMIC` segment yields valid zero rows
  (`.rows ⟨[]⟩`), distinct from `unsupported` and `invalid`;
* `ofFile_rows_cases`: exact characterization of `.rows` outcomes (either no `PT_DYNAMIC` and empty
  rows, or the first `PT_DYNAMIC` segment matching `Headers.dynamicTableMatchesLief` with all
  non-null entries in order followed by the terminating `DT_NULL` row);
* `ofBlob_rows_provenance`: full row provenance connecting `.rows` output to `Silmaril.Elf.parse`,
  the certified `readHeader` and `readProgramHeaders`, the first `PT_DYNAMIC` segment (never
  `SHT_DYNAMIC`), `Headers.dynamicTableMatchesLief`, the checked `Elf64_Dyn.readArray` bridge
  (`Elf64_Dyn.dynFrom_run_ast`), `Elf64_Dyn.decode` for the terminating `DT_NULL` record, and
  1-to-1 `List.Forall₂` correspondence matching `value` to `d_un`, `d_val`, and `d_ptr.fileAddr`;
* `ofBlob_rows_headers_agreement`: on the intersection where `Headers.isPie?` inspects the dynamic
  table (`ET_DYN` without `PT_INTERP` and with `PT_DYNAMIC`), any `.rows` outcome of
  `DynamicEntries.ofBlob` guarantees `Headers.isPie?` is defined and inspects the exact same
  `PT_DYNAMIC` segment and `A.dynamic` entries.

NOT CLAIMED. Agreement with upstream SQLELF/LIEF is checked on the fixtures in `Tests` against a
pinned upstream run (`sqlelf` `b6546b0`, LIEF `0.17.6`), not proved in general. LIEF may reject a
file that `Silmaril.Elf.parse` accepts, in which case upstream yields no rows. Downstream SQLite
signed 64-bit integer overflow (`value ≥ 2 ^ 63`) is documented in `docs/projects/sqlelf.md` and
is outside this row-projection layer.
-/

@[expose] public section
namespace Silmaril.Elf.Sqlelf.DynamicEntries

open Silmaril.Elf (Parses File Dyn parse)
open Silmaril.Elf.CAbi.Records
open Silmaril.Formats.ELF (ProgramHeader readHeader readProgramHeaders)
open Silmaril.X86.Link (Blob)

/-- `invalid` means exactly that the parse rejects the bytes. -/
theorem ofBlob_invalid_iff (path : String) (F : Blob) :
    ofBlob path F = .invalid ↔ parse F = none :=
  Proofs.Elf.Sqlelf.DynamicEntries.ofBlob_invalid_iff path F

/-- The fields of a projected `DynamicEntryRow`. -/
theorem row?_eq_some {path : String} {machine : Nat} {d : Dyn} {r : DynamicEntryRow}
    (h : row? path machine d = some r) :
    r.path = path ∧ tagName? machine d.tag = some r.tag ∧ r.value = d.val :=
  Proofs.Elf.Sqlelf.DynamicEntries.row?_eq_some h

/-- Every generic gABI `DynTag` maps to its LIEF 0.17.6 name independent of `e_machine`. -/
theorem tagName?_dynTag (machine : Nat) (tag : DynTag) :
    tagName? machine tag.raw.toUInt64.toNat = some (dynTagName tag) :=
  Proofs.Elf.Sqlelf.DynamicEntries.tagName?_dynTag machine tag

/-- A file in profile with no `PT_DYNAMIC` segment yields valid zero rows. -/
theorem ofFile_rows_none_dynamic {path : String} {bytes : Silmaril.Formats.ELF.Bytes} {A : File}
    (hprof : Parse.PhdrsProfile A.header)
    (hmax : A.header.programCount ≤ Headers.maxSegments)
    (hnone : A.phdrs.find? (·.kind == PT_DYNAMIC) = none) :
    ofFile path bytes A = .rows ⟨[]⟩ :=
  Proofs.Elf.Sqlelf.DynamicEntries.ofFile_rows_none_dynamic hprof hmax hnone

/-- Exact characterization of `.rows` outcomes of `ofFile`. -/
theorem ofFile_rows_cases {path : String} {bytes : Silmaril.Formats.ELF.Bytes} {A : File}
    {t : DynamicEntriesTable String} (h : ofFile path bytes A = .rows t) :
    Parse.PhdrsProfile A.header ∧ A.header.programCount ≤ Headers.maxSegments ∧
      ((A.phdrs.find? (·.kind == PT_DYNAMIC) = none ∧ t.rows = []) ∨
       ∃ ptDyn rs nullVal,
         A.phdrs.find? (·.kind == PT_DYNAMIC) = some ptDyn ∧
         Headers.dynamicTableMatchesLief bytes A ptDyn = true ∧
         List.Forall₂ (fun r d => row? path A.header.machine d = some r) rs A.dynamic ∧
         Silmaril.Formats.ELF.readLE bytes (ptDyn.offset + 16 * A.dynamic.length + 8) 8 =
           some nullVal ∧
         t.rows = rs ++ [⟨path, "NULL", nullVal⟩]) :=
  Proofs.Elf.Sqlelf.DynamicEntries.ofFile_rows_cases h

/-- A `rows` outcome comes from a parse of the file. -/
theorem ofBlob_rows {path : String} {F : Blob} {t : DynamicEntriesTable String}
    (h : ofBlob path F = .rows t) :
    ∃ A, Parses F A ∧ ofFile path F.bytes A = .rows t :=
  Proofs.Elf.Sqlelf.DynamicEntries.ofBlob_rows h

/-- Full row provenance: a `.rows` outcome comes from a certified header and program-header table
and either has no `PT_DYNAMIC` segment (zero rows) or matches the raw C ABI `Elf64_Dyn` records
of the first `PT_DYNAMIC` segment (`readArray` + terminating `DT_NULL` via `decode`), preserving
order, duplicates, emitted `DT_NULL`, and the raw 64-bit `d_un` / `d_val` / `d_ptr` word. -/
theorem ofBlob_rows_provenance {path : String} {F : Blob} {t : DynamicEntriesTable String}
    (h : ofBlob path F = .rows t) :
    ∃ A, Parses F A ∧
      readHeader F.bytes = some A.header ∧
      readProgramHeaders F.bytes A.header = some A.phdrs ∧
      ((A.phdrs.find? (·.kind == PT_DYNAMIC) = none ∧ A.dynamic = [] ∧ t.rows = []) ∨
       ∃ ptDyn raws nullRaw,
         A.phdrs.find? (·.kind == PT_DYNAMIC) = some ptDyn ∧
         Headers.dynamicTableMatchesLief F.bytes A ptDyn = true ∧
         Elf64_Dyn.readArray (toKBytes F) ptDyn.offset (ptDyn.fileSize / 16) = some raws ∧
         A.dynamic = raws.map Elf64_Dyn.toAst ∧
         Elf64_Dyn.decode (toKBytes F) (ptDyn.offset + 16 * raws.length) = some nullRaw ∧
         nullRaw.d_tag = Constants.Dynamic.DT_NULL ∧
         List.Forall₂
           (fun r d =>
             r.path = path ∧
             tagName? A.header.machine d.d_tag.toUInt64.toNat = some r.tag ∧
             r.value = d.d_un.toNat ∧
             r.value = d.d_val.toNat ∧
             r.value = d.d_ptr.fileAddr.toNat)
           t.rows (raws ++ [nullRaw])) :=
  Proofs.Elf.Sqlelf.DynamicEntries.ofBlob_rows_provenance h

/-- Agreement with `Headers.isPie?` on their intersection (`ET_DYN` without `PT_INTERP`, with
`PT_DYNAMIC`): when `DynamicEntries.ofBlob` produces `.rows`, `Headers.isPie?` is defined and
inspects the exact same `PT_DYNAMIC` segment and `A.dynamic` entries. -/
theorem ofBlob_rows_headers_agreement {path : String} {F : Blob} {t : DynamicEntriesTable String}
    {A : File} {ptDyn : ProgramHeader}
    (h : ofBlob path F = .rows t)
    (hA : Parses F A)
    (hdynType : A.header.fileType = Silmaril.Elf.CAbi.Header.ET_DYN.toNat)
    (hnoInterp : A.phdrs.any (·.kind == PT_INTERP) = false)
    (hfind : A.phdrs.find? (·.kind == PT_DYNAMIC) = some ptDyn) :
    Headers.isPie? F.bytes A =
      some (match A.dynamic.find? (·.tag == Headers.DT_FLAGS_1) with
            | some d => (d.val &&& Headers.DF_1_PIE) != 0
            | none => false) :=
  Proofs.Elf.Sqlelf.DynamicEntries.ofBlob_rows_headers_agreement h hA hdynType hnoInterp hfind

end Silmaril.Elf.Sqlelf.DynamicEntries
