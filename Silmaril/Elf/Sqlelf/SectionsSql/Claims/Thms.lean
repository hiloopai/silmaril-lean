module

public import Silmaril.Elf.Sqlelf.SectionsSql.Claims.Defs
public import Silmaril.Elf.Sqlelf.SectionsSql.Thms
import Silmaril.Proofs.Elf.Sqlelf.SectionsSql.Claims.Basic

/-! # Claims about one file's `elf_sections` table: what they mean

PROVED (standard axioms):

* `summary_eq_table_iff`: `summary path F = .table ids` exactly when `ofBlob` gives a table whose
  rows have the rowids `ids`, in order. `summary_eq_invalid_iff` and `summary_eq_unsupported_iff`
  give the other outcomes their meaning.
* `cellsAt?_eq_some`: `cellsAt? path F k = some cs` gives a row of that table with rowid `k` and
  cells `cs`.
* `cellsAt?_eq_some_section`: those cells are the `elf_sections` row of a section of a parse of
  `F` (`Sections.row?`), encoded as `SectionsSql.Encodes` says, so `decodeRow` reads the row back.

These theorems are conditional. They give a concrete claim its meaning but establish no claim about
any file. Only a theorem stating a claim about a given file does.
-/

@[expose] public section
namespace Silmaril.Elf.Sqlelf.SectionsSql.Claims

open Silmaril.SQLite.Relational
open Silmaril.Elf (Parses parse)
open Silmaril.X86.Link (Blob)

theorem summary_eq_table_iff {path : String} {F : Blob} {ids : List (Option Int64)} :
    summary path F = .table ids ↔
      ∃ t, ofBlob semantics path F = .table t ∧ t.rows.map TableRow.rowId? = ids :=
  Proofs.Elf.Sqlelf.SectionsSql.Claims.summary_eq_table_iff

theorem summary_eq_invalid_iff {path : String} {F : Blob} :
    summary path F = .invalid ↔ parse F = none :=
  Proofs.Elf.Sqlelf.SectionsSql.Claims.summary_eq_invalid_iff

theorem summary_eq_unsupported_iff {path : String} {F : Blob} :
    summary path F = .unsupported ↔ Sections.ofBlob path F = .unsupported :=
  Proofs.Elf.Sqlelf.SectionsSql.Claims.summary_eq_unsupported_iff

theorem cellsAt?_eq_some {path : String} {F : Blob} {k : Int64} {cs : List SqlValue}
    (h : cellsAt? path F k = some cs) :
    ∃ t, ofBlob semantics path F = .table t ∧
      ∃ row ∈ t.rows, row.rowId? = some k ∧ List.ofFn row.get = cs :=
  Proofs.Elf.Sqlelf.SectionsSql.Claims.cellsAt?_eq_some h

/-- The cells of a claimed row are a parsed section's `elf_sections` row, encoded losslessly. -/
theorem cellsAt?_eq_some_section {path : String} {F : Blob} {k : Int64} {cs : List SqlValue}
    (h : cellsAt? path F k = some cs) :
    ∃ A, Parses F A ∧ ∃ sec ∈ A.sections, ∃ r, Sections.row? path F.bytes sec = some r ∧
      ∃ v : Fin 6 → SqlValue, Encodes r v ∧ List.ofFn v = cs :=
  Proofs.Elf.Sqlelf.SectionsSql.Claims.cellsAt?_eq_some_section h

end Silmaril.Elf.Sqlelf.SectionsSql.Claims
