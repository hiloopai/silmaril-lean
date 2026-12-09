module

public import Silmaril.Elf.Sqlelf.SectionsSql.Defs

/-! # Claims about one file's `elf_sections` table

Two observations of `SectionsSql.ofBlob semantics path F`, the table SQLELF's `elf_sections`
becomes for the file `F` at `path`. A concrete theorem about a file is an equation between one of
them and a literal, closed by the kernel. `sqlelf-pages` (`docs/projects/sqlelf.md`) reads such
theorems back from their statements to show which rows of the explorer's table they check:

* `summary path F` is the outcome with the table replaced by its rowids. The four outcomes stay
  apart: `invalid`, `unsupported`, `overflow`, and `table`, which may have zero rows.
  `summary path F = .table [some 1, some 2]` says there is a table and it has exactly two rows,
  with rowids `1` and `2`, in that order.
* `cellsAt? path F k` gives the cells of the row with rowid `k`, in the column order of
  `SectionsSql.schema` (`path`, `name`, `offset`, `size`, `type`, `content`). It is `none` when
  there is no table or no row has that rowid. `cellsAt? path F k = some cs` says the row exists and
  holds `cs`. `cellsAt? path F k ≠ some cs` refutes that claim.

`Claims.Thms` relates both to the table (`summary_eq_table_iff`, `cellsAt?_eq_some_iff`).
-/

@[expose] public section
namespace Silmaril.Elf.Sqlelf.SectionsSql.Claims

open Silmaril.SQLite.Relational
open Silmaril.X86.Link (Blob)

/-- An outcome of `ofBlob`, with a table replaced by the rowids of its rows. -/
inductive Summary where
  /-- The ELF parse rejects the bytes. -/
  | invalid
  /-- The file parses, but its rows are outside the modeled profile. -/
  | unsupported
  /-- The rows exist, but a value has no SQLite `INTEGER`. -/
  | overflow (reason : Overflow)
  /-- A present table: the rowids of its rows, in order. `[]` is a table with zero rows. -/
  | table (rowids : List (Option Int64))
  deriving DecidableEq

/-- The summary of `elf_sections` of the file `F` at `path`. -/
def summary (path : String) (F : Blob) : Summary :=
  match ofBlob semantics path F with
  | .invalid => .invalid
  | .unsupported => .unsupported
  | .overflow e => .overflow e
  | .table t => .table (t.rows.map TableRow.rowId?)

/-- The cells of the row with rowid `k` of `elf_sections` of the file `F` at `path`, in column
order. `none` when there is no table or no such row. -/
def cellsAt? (path : String) (F : Blob) (k : Int64) : Option (List SqlValue) :=
  match ofBlob semantics path F with
  | .table t => (t.rows.find? (·.rowId? == some k)).map fun row => List.ofFn row.get
  | _ => none

end Silmaril.Elf.Sqlelf.SectionsSql.Claims
