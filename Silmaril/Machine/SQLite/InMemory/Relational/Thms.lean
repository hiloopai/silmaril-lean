module

public import Silmaril.Machine.SQLite.InMemory.Relational.Defs
public import Silmaril.Semantics.SQLite.Relational.Executor.Catalog.Thms
import Silmaril.Proofs.Machine.SQLite.InMemory.Relational

@[expose] public section

namespace Silmaril.Machine.SQLite.InMemory.Relational

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.CatalogExecutor (Target)

variable {Expr : Type} {sem : TableSemantics SqlValue Affinity Expr}

namespace RowObserves

/-- A denoted row reads every schema column as the matching D3 value. -/
theorem readCell {schema : TableSchema Affinity Expr} {raw : Row}
    {row : TableRow ValueModel.sqlValue schema} (h : RowObserves schema raw row)
    (column : schema.Index) :
    raw.readCell column.val = .ok (row.get column) :=
  Silmaril.Proofs.Machine.SQLite.InMemory.Relational.rowObserves_readCell h column

end RowObserves

/-- Row-list point reads commute with D3's target lookup. -/
theorem readCellRows_eq_lookup {schema : TableSchema Affinity Expr}
    {rawRows : List Row} {rows : List (TableRow ValueModel.sqlValue schema)}
    (h : List.Forall₂ (RowObserves schema) rawRows rows)
    (column : schema.Index) (key : Int64) :
    readCellRows rawRows column.val key =
      .ok ((rows.find? (fun row => row.rowId? == some key)).map (fun row => row.get column)) :=
  Silmaril.Proofs.Machine.SQLite.InMemory.Relational.readCellRows_eq_lookup h column key

/-- A table denotation makes the detached in-memory point read equal to the D3
catalog target lookup.  This is the first supported commuting square: successful
rowid/column reads over an admitted table have the same optional cell as the
schema-indexed `CatalogExecutor.Target`. -/
theorem TableObserves.readCell_eq_lookup {schema : TableSchema Affinity Expr}
    {raw : Table} {table : CheckedTable ValueModel.sqlValue sem schema}
    (h : TableObserves (sem := sem) schema raw table)
    (column : schema.Index) (key : Int64) :
    raw.readCell column.val key = .ok ((⟨schema, column, table⟩ : Target sem).lookup key) :=
  Silmaril.Proofs.Machine.SQLite.InMemory.Relational.tableObserves_readCell_eq_lookup h column key

/-- The same commuting result in relational-observation form. -/
theorem TableObserves.readCell_matches {schema : TableSchema Affinity Expr}
    {raw : Table} {table : CheckedTable ValueModel.sqlValue sem schema}
    (h : TableObserves (sem := sem) schema raw table)
    (column : schema.Index) (key : Int64) {cell : Option SqlValue}
    (read : raw.readCell column.val key = .ok cell) :
    (⟨schema, column, table⟩ : Target sem).Matches key cell :=
  Silmaril.Proofs.Machine.SQLite.InMemory.Relational.tableObserves_readCell_matches h column key read

/-- Database observations expose the checked table named by an admitted catalog
entry.  This theorem keeps the database-level claim narrow: it only recovers the
named table and its table-level denotation, not any SQL feature beyond the
admitted catalog. -/
theorem DatabaseObserves.table {catalog : String → Option (CatalogEntry sem)}
    {memory : Silmaril.Formats.Sqlite.Vdbe.Database}
    {db : PackedDatabase ValueModel.sqlValue sem} (h : DatabaseObserves catalog memory db)
    {name : String} {entry : CatalogEntry sem} (found : catalog name = some entry) :
    (∃ vmTable, memory entry.2.1.database entry.2.1.root = some vmTable ∧
      vmTable.entries = entry.2.2.1.rows.map fun row => (row.rowid.toInt, row.cells)) ∧
    db name = some ⟨entry.1, entry.2.2.2⟩ ∧
      TableObserves (sem := sem) entry.1 entry.2.2.1 entry.2.2.2 :=
  Silmaril.Proofs.Machine.SQLite.InMemory.Relational.databaseObserves_table h found

end Silmaril.Machine.SQLite.InMemory.Relational
