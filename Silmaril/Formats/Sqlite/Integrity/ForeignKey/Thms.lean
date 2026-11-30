module
public import Silmaril.Formats.Sqlite.Integrity.ForeignKey.Defs
public import Silmaril.Formats.Sqlite.Integrity.Catalog.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.ForeignKey

public section
namespace Silmaril.Formats.Sqlite.Integrity

theorem foreignKeysOk_iff (interp : Interpretation) (db : Database) :
    foreignKeysOk interp db = true ↔ ForeignKeysHold db (objects interp db) :=
  decide_eq_true_iff

/-- With distinct table names (a catalog check of both profiles), the decoded
foreign-key condition is the inclusion dependency of each declared key over
the relational view of the tables. -/
theorem foreignKeysHold_iff_inclusion (db : Database) (objects : List Object)
    (names : (objects.map fun object => nameKey object.row.name).Nodup) :
    ForeignKeysHold db objects ↔
      ∀ table ∈ tablesOf objects, ∀ key ∈ table.2.foreignKeys,
        Inclusion (relational db objects) table.1.row.name key.column key.parent
          key.parentColumn :=
  Proofs.Formats.Sqlite.Integrity.foreignKeysHold_iff_inclusion db objects names

/-- On a database passing either profile, the relational view of a catalog
table is its decoded rows. -/
theorem relational_table (db : Database) (objects : List Object)
    (names : (objects.map fun object => nameKey object.row.name).Nodup)
    (table : Object × TableDef) (mem : table ∈ tablesOf objects) :
    relational db objects table.1.row.name = some ((tableRows db table).map Row.values) :=
  (Proofs.Formats.Sqlite.Integrity.mem_relational names _ _).mpr ⟨table, mem, rfl, rfl⟩

end Silmaril.Formats.Sqlite.Integrity
