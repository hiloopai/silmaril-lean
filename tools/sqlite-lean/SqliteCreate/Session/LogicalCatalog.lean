module

public import SqliteCreate.Session.Database
public import Silmaril.Formats.Sqlite.Vdbe.Defs
public import Silmaril.Semantics.SQLite.Relational.Affinity.Defs

/-! Finite read observations. No file image, cursor, writable store or parser
is needed to state a result on these tables. Construction alone does not
certify correspondence to any bytes. -/

@[expose] public section
namespace SqliteSession

open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.BTree.Query (ReadModel)
open Silmaril.Machine.SQLite.VirtualMachine.Writable (Rows)
open Silmaril.SQLite.Relational (Affinity)

/-- Read metadata in declaration order. Collation is a name, not executable
comparison semantics. The default is the value used for an absent tail slot. -/
structure LogicalColumn where
  affinity : Affinity
  collation : String := "BINARY"
  defaultValue : Value := .null

/-- Visible slots after alias, default and REAL decoding. The hidden signed
rowid remains the key even when an alias is visible in the row. -/
structure LogicalTable where
  table : Table
  info : List LogicalColumn
  rows : Rows

/-- All schema records, including non-table objects, plus one decoded table
per table declaration. Physical root numbers are local to the source image. -/
structure LogicalCatalog where
  schema : Rows
  tables : List LogicalTable

def LogicalCatalog.rootRows (db : LogicalCatalog) (root : Nat) : Option Rows :=
  if root == 1 then some db.schema
  else (db.tables.find? (·.table.root == root)).map (·.rows)

/-- Slot zero of the read-only VM sees the same keyed lists. Index roots
and other database slots have no rowid table in this observation. -/
def LogicalCatalog.database (db : LogicalCatalog) : Vdbe.Database :=
  fun slot root => if slot == 0 then
    (db.rootRows root).map ReadModel.ofList
  else none

theorem LogicalCatalog.database_of_rootRows {db : LogicalCatalog} {root : Nat} {rows : Rows}
    (h : db.rootRows root = some rows) :
    db.database 0 root = some (ReadModel.ofList rows) := by
  simp [database, h]

-- Admission excludes shadowing. selectRows supplies the declared alias label.
def LogicalTable.normalizeKey (name : String) : String :=
  if ["oid", "_rowid_"].contains name.toLower then "rowid" else name

def LogicalTable.select (t : LogicalTable) (columns : Option (List String))
    (test : Option KeyTest) (order : Option (String × Bool)) : Except String Result :=
  selectRows t.table t.rows (columns.map (·.map normalizeKey))
    (test.map fun p => { p with column := normalizeKey p.column })
    (order.map fun (key, desc) => (normalizeKey key, desc))

end SqliteSession
