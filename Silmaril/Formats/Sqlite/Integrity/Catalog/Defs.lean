module
public import Silmaril.Formats.Sqlite.Integrity.Physical.Defs

/-! # Catalog: `sqlite_schema` rows and their interpreted definitions

Page one is the `sqlite_schema` table leaf. Its records are schema rows;
the trusted `Interpretation` gives each row's SQL its restricted meaning. The
slice does not parse SQL: verdicts hold relative to the interpretation, which
must be the schema reader's (see `README.md`, "Trust boundary").

Two outcomes are kept apart. SQL the interpretation does not read
(`interp sql = none`) is outside the supported language, so the database is
`unsupported`. SQL it does read, but whose declared type, name or table
disagrees with the row's `type`, `name` or `tbl_name`, is a malformed schema:
stock SQLite refuses to load it (`sqlite3CheckObjectName`, `sqlite3.c`
127886–127893, with the default `bExtraSchemaChecks` and `writable_schema`
off). That is a catalog failure, so the database is `invalid`. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity

/-- SQLite compares schema names ignoring ASCII case (`sqlite3StrICmp`). -/
def nameKey (name : String) : List Char := name.toList.map Char.toLower

def SameName (a b : String) : Prop := nameKey a = nameKey b

instance (a b : String) : Decidable (SameName a b) := inferInstanceAs (Decidable (_ = _))

def Database.schemaCells (db : Database) : List Cell := db.cellsAt .table 1

def objectOf? (interp : Interpretation) (cell : Cell) : Option Object := do
  let row ← SchemaRow.ofRecord? cell.record
  let definition ← interp row.sql
  pure ⟨row, definition⟩

/-- The interpreted schema objects, in schema-cell order. -/
def objects (interp : Interpretation) (db : Database) : List Object :=
  db.schemaCells.filterMap (objectOf? interp)

namespace Definition
def kind : Definition → LeafKind
  | .table _ => .table
  | .index _ => .index
def typeName : Definition → String
  | .table _ => "table"
  | .index _ => "index"
end Definition

def Object.table? (object : Object) : Option TableDef :=
  match object.definition with
  | .table table => some table
  | .index _ => none

def Object.index? (object : Object) : Option IndexDef :=
  match object.definition with
  | .table _ => none
  | .index index => some index

def tablesOf (objects : List Object) : List (Object × TableDef) :=
  objects.filterMap fun object => object.table?.map (object, ·)

def indexesOf (objects : List Object) : List (Object × IndexDef) :=
  objects.filterMap fun object => object.index?.map (object, ·)

/-- The table object an index belongs to: the first table whose SQL declares
the name the index's SQL names after `ON`. Both names come from the
interpreted SQL, not from the rows' `name` and `tbl_name` columns, which
`CatalogValid.agrees` checks against them. -/
def indexTable? (objects : List Object) (index : Object) : Option (Object × TableDef) :=
  (tablesOf objects).find? fun table =>
    nameKey table.1.definition.name == nameKey index.definition.tableName

/-! ## Support: what the interpretation must deliver -/

/-- A schema cell is in the supported language: its record has the schema-row
shape and the interpretation reads its SQL. Whether the row's `type`, `name`
and `tbl_name` agree with that SQL is a validity check (`Object.Agrees`), not
a support condition. -/
def SchemaCellSupported (interp : Interpretation) (cell : Cell) : Prop :=
  ∃ row ∈ SchemaRow.ofRecord? cell.record, (interp row.sql).isSome

instance (interp : Interpretation) (cell : Cell) : Decidable (SchemaCellSupported interp cell) := by
  unfold SchemaCellSupported; infer_instance

/-- Column positions reported by the interpretation lie within the tables they
refer to, and an index has at least one column. -/
def Object.Coherent (objects : List Object) (object : Object) : Prop :=
  match object.definition with
  | .table table =>
    (∀ i ∈ table.rowidAlias, i < table.arity) ∧ (∀ i ∈ table.notNull, i < table.arity) ∧
      (∀ i ∈ table.integerAffinity, i < table.arity) ∧
      ∀ key ∈ table.foreignKeys, key.column < table.arity ∧
        ∀ parent ∈ tablesOf objects, SameName parent.1.row.name key.parent →
          key.parentColumn < parent.2.arity
  | .index index => index.columns ≠ [] ∧
      ∀ table ∈ indexTable? objects object, ∀ i ∈ index.columns, i < table.2.arity

instance (objects : List Object) (object : Object) : Decidable (object.Coherent objects) := by
  unfold Object.Coherent; split <;> infer_instance

/-! ## Validity: what SQLite would reject -/

/-- The row's `type`, `name` and `tbl_name` agree with what its SQL declares,
ignoring ASCII case. When SQLite loads the schema it re-parses each row's SQL
and compares the parsed object's type, name and table with the row using
`sqlite3_stricmp` (`sqlite3CheckObjectName`, `sqlite3.c` 127886–127893). A
mismatch makes the schema corrupt. For a table, the table is its own name
(line 128086); for an index, it is the `ON` table (line 130937).

`SameName` folds only ASCII letters, as `sqlite3_stricmp` does: other UTF-8
bytes compare exactly. So a row spelled `QP` matches SQL declaring `qp`, while
non-ASCII case variants do not match. -/
def Object.Agrees (object : Object) : Prop :=
  SameName object.row.type object.definition.typeName ∧
    SameName object.row.name object.definition.name ∧
    SameName object.row.tableName object.definition.tableName

instance (object : Object) : Decidable object.Agrees := by unfold Object.Agrees; infer_instance

/-- The catalog checks: page one is a table leaf, names are distinct, each
row's `type`, `name` and `tbl_name` agree with its SQL (so a table's
`tbl_name` is its own name), each index names an existing table, the roots
together with page one own every page exactly once, and each root is a leaf
of its object's kind. -/
structure CatalogValid (db : Database) (objects : List Object) : Prop where
  schemaRoot : ∃ leaf ∈ db.leaf? 1, leaf.kind = .table
  names : (objects.map fun object => nameKey object.row.name).Nodup
  agrees : ∀ object ∈ objects, object.Agrees
  indexTables : ∀ index ∈ indexesOf objects,
    ∃ table ∈ tablesOf objects,
      SameName table.1.definition.name index.1.definition.tableName
  ownership : Ownership db.header.pageCount (objects.map (·.row.rootPage))
  roots : ∀ object ∈ objects, ∃ leaf ∈ db.leaf? object.row.rootPage,
    leaf.kind = object.definition.kind

def catalogOk (db : Database) (objects : List Object) : Bool :=
  decide (∃ leaf ∈ db.leaf? 1, leaf.kind = .table) &&
    decide (objects.map fun object => nameKey object.row.name).Nodup &&
    decide (∀ object ∈ objects, object.Agrees) &&
    decide (∀ index ∈ indexesOf objects,
      ∃ table ∈ tablesOf objects,
        SameName table.1.definition.name index.1.definition.tableName) &&
    ownershipOk db.header.pageCount (objects.map (·.row.rootPage)) &&
    decide (∀ object ∈ objects, ∃ leaf ∈ db.leaf? object.row.rootPage,
      leaf.kind = object.definition.kind)

end Silmaril.Formats.Sqlite.Integrity
