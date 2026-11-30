module
public import Silmaril.Formats.Sqlite.Integrity.Catalog.Defs

/-! # Table rows and row constraints

A table row is a table-leaf cell read through its table definition: the
INTEGER PRIMARY KEY column, stored as NULL, takes the rowid. The only row
constraint in scope is NOT NULL; CHECK constraints and type checks need
expression evaluation and affinity, which the slice excludes. -/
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
`ALTER TABLE ADD COLUMN` defaults), and NULL in the INTEGER PRIMARY KEY slot. -/
def TableDef.RecordSupported (table : TableDef) (cell : Cell) : Prop :=
  cell.record.length = table.arity ∧ ∀ i ∈ table.rowidAlias, cell.record[i]? = some .null

instance (table : TableDef) (cell : Cell) : Decidable (table.RecordSupported cell) := by
  unfold TableDef.RecordSupported; infer_instance

def TableDef.NotNull (table : TableDef) (row : Row) : Prop :=
  ∀ i ∈ table.notNull, row.values[i]? ≠ some .null

def NotNullHolds (db : Database) (objects : List Object) : Prop :=
  ∀ table ∈ tablesOf objects, ∀ row ∈ tableRows db table, table.2.NotNull row

instance (db : Database) (objects : List Object) : Decidable (NotNullHolds db objects) := by
  unfold NotNullHolds TableDef.NotNull; infer_instance

end Silmaril.Formats.Sqlite.Integrity
