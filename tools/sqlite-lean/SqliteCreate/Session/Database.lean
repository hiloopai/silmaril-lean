module

public import Silmaril.Machine.SQLite.Session.WriteAdapter.Defs
import Silmaril.Semantics.SQLite.Relational.Affinity.Defs

/-! The shell binds names to the writable VDBE's logical tables. A statement
returns a new snapshot only on success. No file or VM instruction is involved. -/

public section
namespace SqliteSession

open Silmaril.Formats.Sqlite (Value)
open Silmaril.Machine.SQLite.VirtualMachine.Writable
open Silmaril.Machine.SQLite.Session.WriteAdapter

structure Column where
  name : String
  /-- Parsed declared type name. `none` is SQLite's omitted-type declaration. -/
  declared : Option String
  primary : Bool
  notNull : Bool

structure Table where
  name : String
  root : Nat
  columns : List Column
  strict : Bool

/-- One main database. Logical roots double as stable keys and are never
recycled during a session. The store is the sole source of row data. -/
structure Database where
  tables : List Table := []
  nextRoot : Nat := 2
  store : Store := fun _ => none

def Database.catalog (db : Database) : Catalog where
  slot n := if n == 0 then some ⟨0⟩ else none
  root d n := if d.id == 0 && db.tables.any (·.root == n) then some ⟨n⟩ else none

structure KeyTest where
  column : String
  key : Int64

inductive Statement where
  | create (name : String) (columns : List Column) (strict : Bool)
  | drop (name : String)
  | insert (name : String) (columns : Option (List String)) (values : List Row)
  | select (name : String) (columns : Option (List String)) (test : Option KeyTest)
      (order : Option (String × Bool))
  | update (name column : String) (value : Value) (test : KeyTest)
  | delete (name : String) (test : KeyTest)

inductive Result where
  | schema
  | changed (count : Nat)
  | rows (columns : List String) (rows : List Row)

private def same (a b : String) : Bool := a.toLower == b.toLower

private def Database.table (db : Database) (name : String) : Except String (Table × TableId) := do
  let some t := db.tables.find? (same ·.name name) | throw s!"no such table: {name}"
  let some id := db.catalog.resolve 0 t.root | throw "unresolved table root"
  return (t, id)

-- Store.set wraps the old function. Rebuild from live bindings at publication
-- so a long script doesn't retain every previous version of each row list.
private def Database.publish (db : Database) (store : Store) : Database :=
  let live := db.tables.foldl (init := fun _ => none) fun acc t =>
    let id : TableId := ⟨⟨0⟩, ⟨t.root⟩⟩
    match store id with
    | some rows => Store.set acc id rows
    | none => acc
  { db with store := live }

private def checkNames (names : List String) : Except String Unit := do
  unless (names.map String.toLower).Nodup do throw "duplicate column name"

private def Table.column (t : Table) (name : String) : Except String (Column × Nat) := do
  let some found := t.columns.zipIdx.find? (same ·.1.name name)
    | throw s!"no such column: {name}"
  return found

private def Table.checkKey (t : Table) (name : String) : Except String Unit := do
  unless same name "rowid" || t.columns.any (fun c => c.primary && same c.name name) do
    throw "expected rowid or INTEGER PRIMARY KEY"

private def checkNotNull (t : Table) (c : Column) (v : Value) : Except String Unit := do
  if c.notNull && v == .null then throw s!"NOT NULL constraint failed: {t.name}.{c.name}"

private def Column.strictType? (c : Column) : Option Silmaril.SQLite.Relational.StrictType :=
  Silmaril.SQLite.Relational.StrictType.ofDeclaredType c.declared

private def Column.affinity (c : Column) : Silmaril.SQLite.Relational.Affinity :=
  Silmaril.SQLite.Relational.Affinity.ofDeclaredType c.declared

private def Column.isRowidAlias (c : Column) : Bool :=
  c.declared.any (same · "integer")

private def strictTypeName : Silmaril.SQLite.Relational.StrictType → String
  | .int | .integer => "INTEGER"
  | .real => "REAL"
  | .text => "TEXT"
  | .blob => "BLOB"
  | .any => "ANY"

private def toRelValue : Value → Silmaril.SQLite.Relational.SqlValue
  | .null => .null
  | .integer i => .integer i
  | .real bits => .ofRealBits bits
  | .text s => .text (.utf8 s)
  | .blob bytes => .blob bytes.data

private def fromRelValue : Silmaril.SQLite.Relational.SqlValue → Except String Value
  | .null => .ok .null
  | .integer i => .ok (.integer i)
  | .real r => .ok (.real r.bits)
  | .text t => do
      unless t.encoding == .utf8 do throw "unsupported non-UTF-8 text affinity result"
      let some s := String.fromUTF8? t.bytes | throw "unsupported invalid UTF-8 text affinity result"
      return .text s
  | .blob bytes => .ok (.blob ⟨bytes⟩)

private def affinityError (c : Column) : Silmaril.SQLite.Relational.AffinityError → String
  | .unsupported conversion => s!"unsupported affinity conversion {reprStr conversion}: {c.name}"
  | .datatype expected _ => s!"expected {strictTypeName expected}: {c.name}"

private def admitStrict (c : Column) (v : Value) : Except String Value := do
  let some ty := c.strictType? | throw s!"unsupported STRICT column type: {c.name}"
  match ty, v with
  | _, .null => .ok v
  | .any, _ => .ok v
  | .real, .integer i => .ok (.real i.toInt.toFloat.toBits)
  | .int, .integer _ => .ok v
  | .integer, .integer _ => .ok v
  | .real, .real _ => .ok v
  | .text, .text _ => .ok v
  | .blob, .blob _ => .ok v
  | _, _ => .error s!"expected {strictTypeName ty}: {c.name}"

/-- Apply SQLite column affinity at the memory write boundary. The STRICT path
keeps the existing shell profile, while ordinary tables use the shared bounded
affinity model. Unsupported conversions are named errors rather than guesses. -/
private def admitType (t : Table) (c : Column) (v : Value) : Except String Value := do
  if t.strict then
    admitStrict c v
  else
    let converted ← (Silmaril.SQLite.Relational.ColumnType.ordinary c.affinity).apply (toRelValue v)
      |>.mapError (affinityError c)
    fromRelValue converted

private def applyWrite (store : Store) (edit : StateM Store (Except WriteFault Unit)) :
    Except String Store := do
  let (ok, next) := edit.run store
  ok.mapError reprStr
  return next

private def readAll (store : Store) (id : TableId) : Except String Rows := do
  let some rows := (storeReadAll id : StateM Store _).run' store | throw "missing table in store"
  return rows

private def insertRow (t : Table) (id : TableId) (indices : List Nat)
    (store : Store) (values : Row) : Except String Store := do
  unless values.length == indices.length do throw "wrong number of values"
  let row := (indices.zip values).foldl (fun r (i, v) => r.set i v)
    (List.replicate t.columns.length Value.null)
  let rows ← readAll store id
  let primary := t.columns.findIdx? (·.primary)
  let row ← match primary with
    | some i =>
        if t.strict then pure row else
          match t.columns[i]?, row[i]? with
          | some c, some v => pure (row.set i (← admitType t c v))
          | _, _ => pure row
    | none => pure row
  let key ← match primary.bind (row[·]?) with
    | some (.integer i) => pure i.toInt
    | some .null | none => pure rows.nextRowid
    | _ => throw "expected integer primary key"
  if key ≥ 2^63 then throw "random rowid allocation is unsupported"
  let row := match primary with
    | none => row
    | some i => row.set i (.integer (Int64.ofInt key))
  -- SQLite 3.54.1 checks NOT NULL in declaration order after resolving the
  -- rowid, then checks key uniqueness before STRICT type admission.
  let fields := t.columns.zip row
  for (c, v) in fields do checkNotNull t c v
  if (rows.lookup key).isSome then
    let col := ((t.columns.find? (·.primary)).map (·.name)).getD "rowid"
    throw s!"UNIQUE constraint failed: {t.name}.{col}"
  let row ← fields.mapM fun (c, v) => admitType t c v
  applyWrite store (storeInsert id key row)

/-- Project a decoded table in ascending rowid order, using the session SELECT profile. -/
def selectRows (t : Table) (rows : Rows) (columns : Option (List String))
    (test : Option KeyTest) (order : Option (String × Bool)) : Except String Result := do
  let names := columns.getD (t.columns.map (·.name))
  let projection ← names.mapM fun name => do
    if same name "rowid" then
      let primary := t.columns.find? (·.primary)
      return ((primary.map (·.name)).getD "rowid", none)
    let (c, i) ← t.column name
    return (c.name, some i)
  let mut rows := rows
  if let some pred := test then
    t.checkKey pred.column
    rows := rows.filter (·.1 == pred.key.toInt)
  if let some (column, desc) := order then
    t.checkKey column
    if desc then rows := rows.reverse
  let projected ← rows.mapM fun (key, row) => projection.mapM fun (_, index) =>
    match index with
    | none => pure (.integer (Int64.ofInt key))
    | some i => match row[i]? with
      | some v => pure v
      | none => throw "invalid stored row width"
  return .rows (projection.map Prod.fst) projected

/-- Bind and execute one complete statement. A failed multi-row INSERT
publishes none of its intermediate stores. -/
def execute (db : Database) : Statement → Except String (Database × Result)
  | .create name columns strict => do
    if name.toLower.startsWith "sqlite_" then throw "reserved table name"
    if db.tables.any (same ·.name name) then throw s!"table already exists: {name}"
    checkNames (columns.map (·.name))
    if columns.any (fun c => ["rowid", "_rowid_", "oid"].contains c.name.toLower) then
      throw "shadowing rowid is unsupported"
    if (columns.filter (·.primary)).length > 1 then throw "multiple primary keys"
    if columns.any (fun c => c.primary && !c.isRowidAlias) then
      throw "only INTEGER PRIMARY KEY is supported"
    if strict && columns.any (fun c => c.strictType?.isNone) then
      throw "unsupported STRICT column type"
    let t : Table := ⟨name, db.nextRoot, columns, strict⟩
    let next := { db with tables := t :: db.tables, nextRoot := db.nextRoot + 1 }
    let (_, id) ← next.table name
    return ({ next with store := db.store.set id [] }, .schema)
  | .drop name => do
    let (t, _) ← db.table name
    let next := { db with tables := db.tables.filter (·.root != t.root) }
    return (next.publish db.store, .schema)
  | .insert name columns values => do
    let (t, id) ← db.table name
    let indices ← match columns with
      | none => pure (List.range t.columns.length)
      | some names => do
        checkNames names
        names.mapM fun n => Prod.snd <$> t.column n
    let store ← values.foldlM (insertRow t id indices) db.store
    return (db.publish store, .changed values.length)
  | .select name columns test order => do
    let (t, id) ← db.table name
    let result ← selectRows t (← readAll db.store id) columns test order
    return (db, result)
  | .update name column value test => do
    let (t, id) ← db.table name
    t.checkKey test.column
    let (c, i) ← t.column column
    if c.primary then throw "changing the rowid is unsupported"
    let key := test.key.toInt
    let some row := (← readAll db.store id).lookup key | return (db, .changed 0)
    checkNotNull t c value
    let value ← admitType t c value
    let store ← applyWrite db.store (storeInsert id key (row.set i value))
    return (db.publish store, .changed 1)
  | .delete name test => do
    let (t, id) ← db.table name
    t.checkKey test.column
    let key := test.key.toInt
    if ((← readAll db.store id).lookup key).isNone then return (db, .changed 0)
    let store ← applyWrite db.store (storeDelete id key)
    return (db.publish store, .changed 1)

end SqliteSession
