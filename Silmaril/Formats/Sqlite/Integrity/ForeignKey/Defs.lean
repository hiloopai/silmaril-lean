module
public import Silmaril.Formats.Sqlite.Integrity.Rows.Defs
public import Silmaril.Semantics.Relational.Database.Defs

/-! # Foreign keys, separate from both integrity profiles

`PRAGMA integrity_check` and `quick_check` do not check foreign keys; SQLite
reports them through `PRAGMA foreign_key_check`. This file states the
single-column foreign-key condition on decoded rows and relates it to an
inclusion dependency over the repository's relational database model
(`Silmaril.Relational.Database.Dynamic`). Values are compared by storage
class and value (no affinity conversion), and the parent key need not be
declared UNIQUE (SQLite reports a "foreign key mismatch" error instead). -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity

/-- A child row satisfies a foreign key when its column is NULL or some row of
a parent table with the referenced name holds the same value. -/
def ForeignKey.Satisfied (db : Database) (objects : List Object) (key : ForeignKey) (row : Row) : Prop :=
  ∀ value ∈ row.values[key.column]?, value ≠ .null →
    ∃ parent ∈ tablesOf objects, SameName parent.1.row.name key.parent ∧
      ∃ parentRow ∈ tableRows db parent, parentRow.values[key.parentColumn]? = some value

def ForeignKeysHold (db : Database) (objects : List Object) : Prop :=
  ∀ table ∈ tablesOf objects, ∀ key ∈ table.2.foreignKeys, ∀ row ∈ tableRows db table,
    key.Satisfied db objects row

instance (db : Database) (objects : List Object) : Decidable (ForeignKeysHold db objects) := by
  unfold ForeignKeysHold ForeignKey.Satisfied; infer_instance

/-- The decided foreign-key check. -/
def foreignKeysOk (interp : Interpretation) (db : Database) : Bool :=
  decide (ForeignKeysHold db (objects interp db))

/-! ## Bridge to the relational model -/

open Silmaril.Relational

/-- The decoded tables as a dynamic relational database: each table name
(ASCII case folded) maps to its rows' values. -/
def relational (db : Database) (objects : List Object) :
    Database.Dynamic String (UnschematizedTable (List Value)) := fun name =>
  ((tablesOf objects).find? fun table => nameKey table.1.row.name == nameKey name).map
    fun table => (tableRows db table).map Row.values

/-- An inclusion dependency: every non-NULL `column` value of `child` occurs
as a `parentColumn` value of `parent`. -/
def Inclusion (rel : Database.Dynamic String (UnschematizedTable (List Value)))
    (child : String) (column : Nat) (parent : String) (parentColumn : Nat) : Prop :=
  ∀ rows ∈ rel child, ∀ row ∈ rows, ∀ value ∈ row[column]?, value ≠ .null →
    ∃ parentRows ∈ rel parent, ∃ parentRow ∈ parentRows, parentRow[parentColumn]? = some value

end Silmaril.Formats.Sqlite.Integrity
