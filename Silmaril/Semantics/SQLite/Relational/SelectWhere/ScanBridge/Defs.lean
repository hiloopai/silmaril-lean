module

public import Silmaril.Semantics.SQLite.Relational.SelectWhere.Defs
public import Silmaril.Semantics.Relational.Scan.Database.Defs

/-!
# Schema-indexed scan bridge for SQLite SELECT-WHERE footprints

This bridge reuses the generic `Silmaril.Relational.Scan` table and database
presentation. It does not broaden the SELECT-WHERE parser or resolver domain:
callers still supply the already-resolved `Select1` / `SelectN` footprint and
its rows.

SQL `NULL` is represented by the generic nullable cell `none`; every non-NULL
`SqlValue` is a present cell. Input tables keep their list order and duplicate
rows. Successful SELECT-WHERE answers intentionally remain `Answer.ofRows`, so
output rows are observed as a bag: multiplicity is retained and ordering is not
claimed unless a separate ordered theorem uses `Answer.ofOrderedRows`.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.SelectWhere.ScanBridge

open Silmaril.SQLite.Relational (SqlValue)

/-- One homogeneous SQL-value kind for the generic scan layer. -/
inductive Kind where
  | sql

/-- Present generic cells exclude SQL NULL; the generic `Option` cell wrapper
carries NULL as `none`. -/
abbrev PresentSqlValue := {value : SqlValue // value ≠ .null}

abbrev Value : Kind → Type := fun _ => PresentSqlValue

def toCell : SqlValue → Option (Value .sql)
  | .null => none
  | .integer value => some ⟨.integer value, by intro h; cases h⟩
  | .real value => some ⟨.real value, by intro h; cases h⟩
  | .text value => some ⟨.text value, by intro h; cases h⟩
  | .blob bytes => some ⟨.blob bytes, by intro h; cases h⟩

def fromCell : Option (Value .sql) → SqlValue
  | none => .null
  | some value => value.val

/-- Positional schema used for a resolved SELECT-WHERE table of the given width.
Column identities are positions, so duplicate output labels remain outside the
input schema and are carried by `Answer.labels`. -/
def schema (width : Nat) : Silmaril.Relational.Scan.Schema Nat Kind :=
  ⟨width, fun i => (i.val, .sql)⟩

abbrev Row (width : Nat) := Silmaril.Relational.Scan.Row (schema width) Value
abbrev Table (width : Nat) := Silmaril.Relational.Scan.Table (schema width) Value

def rowOfList {width : Nat} (row : List SqlValue) : Row width :=
  fun i => toCell (row.getD i.val .null)

def rowToList {width : Nat} (row : Row width) : List SqlValue :=
  List.ofFn fun i => fromCell (row i)

def tableOfLists {width : Nat} (rows : List (List SqlValue)) : Table width :=
  rows.map rowOfList

def tableToLists {width : Nat} (table : Table width) : List (List SqlValue) :=
  table.map rowToList

/-- A resolved SELECT-WHERE row fits the declared footprint width exactly. This
is the lossless-observation assumption for round-tripping through a schema-indexed
row; evaluator correspondence from `rowOfList` itself does not need it because
both sides use SQLite's NULL fallback for missing cells. -/
def RowsFit (width : Nat) (rows : List (List SqlValue)) : Prop :=
  ∀ row ∈ rows, row.length = width

def lookupRow {width : Nat} (row : Row width) (ref : Fin width) : SqlValue :=
  fromCell (row ref)

/-- Evaluate the existing single-table SELECT-WHERE footprint on a generic
schema-indexed table. -/
def evalTable1 {width : Nat} (meanings : FunctionMeanings)
    (query : Select1 width) (table : Table width) : Result := do
  let rows ← evalEnvs meanings query.projection query.predicate (table.map lookupRow)
  return Answer.ofRows query.labels rows

/-- A schema-indexed product row for the general resolved footprint. Each table
component is indexed by the corresponding entry in `sizes`. -/
abbrev ProductRow (sizes : List Nat) :=
  (table : Fin sizes.length) → Row (sizes.get table)

def productRowOfLists (sizes : List Nat) (row : List (List SqlValue)) : ProductRow sizes :=
  fun table => rowOfList ((row[table.val]?).getD [])

def productRowToLists {sizes : List Nat} (row : ProductRow sizes) : List (List SqlValue) :=
  List.ofFn fun table : Fin sizes.length => rowToList (width := sizes.get table) (row table)

def productRowsOfLists (sizes : List Nat) (rows : List (List (List SqlValue))) :
    List (ProductRow sizes) :=
  rows.map (productRowOfLists sizes)

def productRowsToLists {sizes : List Nat} (rows : List (ProductRow sizes)) :
    List (List (List SqlValue)) :=
  rows.map productRowToLists

def lookupProductRow {sizes : List Nat} (row : ProductRow sizes)
    (ref : QualifiedRef sizes) : SqlValue :=
  fromCell (row ref.tableIndex ref.columnIndex)

/-- Evaluate the existing general SELECT-WHERE footprint on schema-indexed
product rows. -/
def evalProductRows (meanings : FunctionMeanings)
    (query : SelectN) (rows : List (ProductRow query.sizes)) : Result := do
  let out ← evalEnvs meanings query.projection query.predicate (rows.map lookupProductRow)
  return Answer.ofRows query.labels out

/-- A total finite database whose table indices are exactly the resolved FROM
positions. Each component keeps the generic schema for that position's width. -/
def catalog (sizes : List Nat) :
    Silmaril.Relational.Database.Catalog (Fin sizes.length) (Silmaril.Relational.Scan.Schema Nat Kind) :=
  fun table => some (schema (sizes.get table))

abbrev DB (sizes : List Nat) :=
  Silmaril.Relational.Database.Over (catalog sizes)
    (fun tableSchema => Silmaril.Relational.Scan.Table tableSchema Value)

namespace DB

variable {sizes : List Nat}

def table (db : DB sizes) (index : Fin sizes.length) : Table (sizes.get index) :=
  Silmaril.Relational.Database.Over.lookup db index rfl

def ofLists (tables : (index : Fin sizes.length) → List (List SqlValue)) : DB sizes :=
  fun index => tableOfLists (tables index)

def toLists (db : DB sizes) : (index : Fin sizes.length) → List (List SqlValue) :=
  fun index => tableToLists (table db index)

/-- A resolved product-row footprint is compatible with a schema-indexed
database when every component row occurs in its corresponding component table.
The relation preserves duplicates in the footprint list; it does not assert that
the footprint is the full Cartesian product. -/
def SupportsProductRows (db : DB sizes) (rows : List (ProductRow sizes)) : Prop :=
  ∀ productRow ∈ rows, ∀ index, productRow index ∈ table db index

end DB

end Silmaril.SQLite.Relational.SelectWhere.ScanBridge
