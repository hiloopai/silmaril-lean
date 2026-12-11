module

public import Silmaril.Machine.SQLite.InMemory.Relational.Defs
public import Silmaril.Semantics.SQLite.Relational.Executor.Catalog.Thms

public section

namespace Silmaril.Proofs.Machine.SQLite.InMemory.Relational

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.CatalogExecutor (Target)
open Silmaril.Machine.SQLite.InMemory.Relational

variable {Expr : Type} {sem : TableSemantics SqlValue Affinity Expr}

theorem rowObserves_readCell {schema : TableSchema Affinity Expr} {raw : Row}
    {row : TableRow ValueModel.sqlValue schema} (h : RowObserves schema raw row)
    (column : schema.Index) :
    raw.readCell column.val = .ok (row.get column) := by
  rcases h.cell column with ⟨concrete, hget, htransfer⟩
  simp [Row.readCell, hget, htransfer, Except.mapError]

theorem readCellRows_eq_lookup {schema : TableSchema Affinity Expr}
    {rawRows : List Row} {rows : List (TableRow ValueModel.sqlValue schema)}
    (h : List.Forall₂ (RowObserves schema) rawRows rows)
    (column : schema.Index) (key : Int64) :
    readCellRows rawRows column.val key =
      .ok ((rows.find? (fun row => row.rowId? == some key)).map (fun row => row.get column)) := by
  induction rawRows generalizing rows with
  | nil =>
      cases rows with
      | nil => rfl
      | cons _ _ => cases h
  | cons rawHead rawTail ih =>
      cases rows with
      | nil => cases h
      | cons genericHead genericTail =>
          cases h with
          | cons hrow htail =>
              by_cases same : rawHead.rowid = key
              · simp [readCellRows, Row.matchesKey, same, hrow.rowid,
                  rowObserves_readCell hrow column, Except.map]
              · simp [readCellRows, Row.matchesKey, same, hrow.rowid, ih htail]

theorem tableObserves_readCell_eq_lookup {schema : TableSchema Affinity Expr}
    {raw : Table} {table : CheckedTable ValueModel.sqlValue sem schema}
    (h : TableObserves (sem := sem) schema raw table)
    (column : schema.Index) (key : Int64) :
    raw.readCell column.val key = .ok ((⟨schema, column, table⟩ : Target sem).lookup key) := by
  exact readCellRows_eq_lookup h.2 column key

theorem tableObserves_readCell_matches {schema : TableSchema Affinity Expr}
    {raw : Table} {table : CheckedTable ValueModel.sqlValue sem schema}
    (h : TableObserves (sem := sem) schema raw table)
    (column : schema.Index) (key : Int64) {cell : Option SqlValue}
    (read : raw.readCell column.val key = .ok cell) :
    (⟨schema, column, table⟩ : Target sem).Matches key cell := by
  have eq := tableObserves_readCell_eq_lookup h column key
  rw [eq] at read
  injection read with cellEq
  rw [← cellEq]
  exact (Silmaril.SQLite.Relational.CatalogExecutor.Target.lookup_iff _ _ _).mp rfl

theorem databaseObserves_table {catalog : String → Option (CatalogEntry sem)}
    {memory : Silmaril.Formats.Sqlite.Vdbe.Database}
    {db : PackedDatabase ValueModel.sqlValue sem} (h : DatabaseObserves catalog memory db)
    {name : String} {entry : CatalogEntry sem} (found : catalog name = some entry) :
    (∃ vmTable, memory entry.2.1.database entry.2.1.root = some vmTable ∧
      vmTable.entries = entry.2.2.1.rows.map fun row => (row.rowid.toInt, row.cells)) ∧
    db name = some ⟨entry.1, entry.2.2.2⟩ ∧
      TableObserves (sem := sem) entry.1 entry.2.2.1 entry.2.2.2 := by
  simpa [DatabaseObserves, found] using h name

end Silmaril.Proofs.Machine.SQLite.InMemory.Relational
