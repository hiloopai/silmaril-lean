module
public import Silmaril.Formats.Sqlite.Integrity.Catalog.Defs

/-! # Table rows and row constraints

A table row is a table-leaf cell read through its table definition: the
INTEGER PRIMARY KEY column, stored as NULL, takes the rowid.

Stock SQLite checks each column of each row in both profiles
(`sqlite3.c` 147232–147353): NOT NULL ("NULL value in", line 147296), and
for a non-STRICT table a type check chosen by the column's affinity. A
BLOB-affinity column (no declared type) has no type check. An
INTEGER-affinity column fails exactly when it holds TEXT that NUMERIC
affinity would convert to a number ("TEXT value in", line 147347). Deciding
that needs SQLite's numeric-text grammar, which the slice does not model. So
TEXT in an INTEGER-affinity column is outside the supported domain
(`TableDef.AffinitySupported`). NULL, INTEGER, REAL and BLOB values pass that
check (`OP_IsType` mask `0x1b`), and they are the only values left. In the
supported domain the stock type check therefore never fires, and NOT NULL
is the only row constraint. TEXT, REAL and NUMERIC affinity, STRICT tables and
CHECK constraints are outside the interpretation's language. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity

structure Row where
  rowid : Int64
  values : List Value
  deriving DecidableEq

def TableDef.row (table : TableDef) (cell : Cell) : Row :=
  let rowid := cell.rowid.getD 0
  ⟨rowid, match table.rowidAlias with
    | some i => cell.record.set i (.integer rowid)
    | none => cell.record⟩

/-- The rows of a table object, in rowid order. -/
def tableRows (db : Database) (table : Object × TableDef) : List Row :=
  (db.cellsAt .table table.1.row.rootPage).map table.2.row

/-- The record shape the slice reads: one value per declared column (no
`ALTER TABLE ADD COLUMN` defaults), NULL in the INTEGER PRIMARY KEY slot, and
no REAL NaN, which SQLite reads as NULL (`Value.isNaN`). -/
def TableDef.RecordSupported (table : TableDef) (cell : Cell) : Prop :=
  cell.record.length = table.arity ∧ (∀ i ∈ table.rowidAlias, cell.record[i]? = some .null) ∧
    ∀ value ∈ cell.record, Value.isNaN value = false

instance (table : TableDef) (cell : Cell) : Decidable (table.RecordSupported cell) := by
  unfold TableDef.RecordSupported; infer_instance

/-- No INTEGER-affinity column holds TEXT. Stock SQLite's non-STRICT type
check reports such TEXT when it converts to a number (line 147347) and
accepts it otherwise. The slice decides neither case, so it leaves both
unsupported. Every value that remains passes that check. -/
def TableDef.AffinitySupported (table : TableDef) (cell : Cell) : Prop :=
  ∀ i ∈ table.integerAffinity, ∀ value ∈ cell.record[i]?, Value.isText value = false

instance (table : TableDef) (cell : Cell) : Decidable (table.AffinitySupported cell) := by
  unfold TableDef.AffinitySupported; infer_instance

/-- NOT NULL ("NULL value in %s.%s", `sqlite3.c` 147296). -/
def TableDef.NotNull (table : TableDef) (row : Row) : Prop :=
  ∀ i ∈ table.notNull, row.values[i]? ≠ some .null

def NotNullHolds (db : Database) (objects : List Object) : Prop :=
  ∀ table ∈ tablesOf objects, ∀ row ∈ tableRows db table, table.2.NotNull row

instance (db : Database) (objects : List Object) : Decidable (NotNullHolds db objects) := by
  unfold NotNullHolds TableDef.NotNull; infer_instance

end Silmaril.Formats.Sqlite.Integrity
