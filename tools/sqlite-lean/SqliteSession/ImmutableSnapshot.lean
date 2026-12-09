module

public import SqliteSession.Input
public import Silmaril.Formats.Sqlite.Record.Defs
import Silmaril.Formats.Sqlite.Integrity.Model.Defs
import Init.Data.Float.Model.Float

/-! A logical reader for one immutable database image. Opening reads only
sqlite_schema. Unsupported objects stay visible there, and selecting one
fails explicitly. There is no writable session or persistence operation. -/

namespace SqliteSession

open Silmaril.Formats.Sqlite
open Silmaril.Machine.SQLite.VirtualMachine.Writable (Row Rows)

namespace ImmutableSnapshot

/-- Supply a complete, ascending rowid scan for each requested table root.
The image also determines the record encoding and logical page bounds. -/
public structure Scan where
  image : File.Image
  read : File.Image → Nat → Except String (List (Int64 × Record.Parsed))

private def drain {C E : Type} [Repr E]
    (next : C → Except E (Option (Int64 × Record.Parsed × C))) :
    Nat → C → List (Int64 × Record.Parsed) → Except String (List (Int64 × Record.Parsed))
  | 0, _, _ => .error "rowid scan exceeded image size"
  | n+1, cursor, acc => do
    let some (key, record, cursor') ← (next cursor).mapError reprStr | return acc.reverse
    drain next n cursor' ((key, record) :: acc)

/-- Bind an opener (with limits supplied by the caller) and its pure next
operation. Every cell occupies at least one byte. Allow one extra EOF step. -/
public def Scan.ofCursor {C E : Type} [Repr E] (image : File.Image)
    (start : File.Image → Nat → Except E C)
    (next : C → Except E (Option (Int64 × Record.Parsed × C))) : Scan where
  image := image
  read img root := do
    drain next (img.source.length + 1) (← (start img root).mapError reprStr) []

private def Scan.rows (scan : Scan) (root : Nat) : Except String Rows := do
  let mut previous := none
  let mut rows := []
  for (key, record) in ← scan.read scan.image root do
    if previous.any (· >= key) then throw s!"out-of-order rowid in root {root}"
    previous := some key
    let some fields := record.values? scan.image.header.encoding
      | throw s!"invalid record in root {root} at rowid {key}"
    rows := (key.toInt, fields.toList) :: rows
  return rows.reverse

private structure Entry where
  kind : String
  name : String
  owner : String
  root : Nat
  sql : Option String

private def entry (image : File.Image) (row : Row) : Except String Entry := do
  let [.text kind, .text name, .text owner, .integer page, ddl] := row
    | throw "invalid sqlite_schema record"
  unless ["table", "index", "view", "trigger"].contains kind &&
      !name.isEmpty && !owner.isEmpty && !name.contains '\x00' && !owner.contains '\x00' do
    throw "invalid sqlite_schema object"
  let sql ← match ddl with
    | .text s => do
      if s.isEmpty || s.contains '\x00' then throw s!"invalid schema SQL: {name}"
      pure (some s)
    | .null => do
      unless kind == "index" && name.startsWith "sqlite_autoindex_" do
        throw s!"unexpected NULL schema SQL: {name}"
      pure none
    | _ => throw s!"invalid schema SQL: {name}"
  let root := page.toInt.toNat
  if page < 0 || root == 1 || root > image.pageCount ||
      (root != 0 && (root == image.header.lockPage || image.header.isPointerMapPage root)) ||
      (kind == "index" && root == 0) || (["view", "trigger"].contains kind && root != 0) then
    throw s!"invalid schema root: {name}"
  if (kind == "table" || kind == "view") && owner != name then
    throw s!"invalid schema owner: {name}"
  return ⟨kind, name, owner, root, sql⟩

end ImmutableSnapshot

public structure ImmutableSnapshot where
  private mk ::
  private scan : ImmutableSnapshot.Scan
  private schema : Rows
  private objects : List ImmutableSnapshot.Entry

namespace ImmutableSnapshot

/-- Keep the exact schema rowids, SQL (including NULL) and physical roots. -/
public def «open» (scan : Scan) : Except String ImmutableSnapshot := do
  let schema ← scan.rows 1
  let objects ← schema.mapM fun (_, row) => entry scan.image row
  let names := objects.map fun e => (e.kind == "trigger", e.name.toLower)
  unless names.Nodup do throw "duplicate sqlite_schema name"
  let roots : List Nat := objects.filterMap fun e => if e.root == 0 then none else some e.root
  unless roots.Nodup do throw "duplicate sqlite_schema root"
  return ⟨scan, schema, objects⟩

private def catalog : Table :=
  ⟨"sqlite_schema", 1, ["type", "name", "tbl_name", "rootpage", "sql"].map
    (fun name => ⟨name, .any, false, false⟩), false⟩

private def declaration (e : Entry) : Except String Table := do
  let some sql := e.sql | throw "missing CREATE TABLE"
  let [frame] := (← frames sql).toList | throw "expected one CREATE TABLE"
  let .create name columns strict ← frame.parse | throw "expected CREATE TABLE"
  unless name == e.name do throw "catalog name mismatch"
  unless (columns.map (·.name.toLower)).Nodup do throw "duplicate column name"
  if columns.any (fun c => ["rowid", "_rowid_", "oid"].contains c.name.toLower) then
    throw "shadowed rowid"
  if (columns.filter (·.primary)).length > 1 ||
      columns.any (fun c => c.primary && c.kind != .integer) then
    throw "unsupported primary key"
  return ⟨name, e.root, columns, strict⟩

private def decode (table : Table) (key : Int) (fields : Row) : Except String Row := do
  unless fields.length == table.columns.length do
    throw s!"unsupported record width in {table.name} at rowid {key}"
  (table.columns.zip fields).mapM fun (col, value) => do
    if col.primary then
      unless value == .null do throw s!"expected NULL alias slot: {table.name}.{col.name}"
      return .integer (Int64.ofInt key)
    if Integrity.Value.isNaN value then return .null
    if let (.real, .integer i) := (col.kind, value) then
      return .real (Float.Model.ofInt64 i).toBits
    return value

/-- SELECT only. Index, trigger and view definitions are metadata. Table SQL
must be admitted in full before a user root can be opened. -/
public def query (snapshot : ImmutableSnapshot) (stmt : Statement) : Except String Result := do
  let .select name columns test order := stmt | throw "immutable snapshot requires SELECT"
  if ["sqlite_schema", "sqlite_master"].contains name.toLower then
    return ← selectRows catalog snapshot.schema columns test order
  let some e := snapshot.objects.find? (fun e => e.kind != "trigger" && e.name.toLower == name.toLower)
    | throw s!"no such table: {name}"
  unless e.kind == "table" && e.root != 0 do throw s!"unsupported {e.kind}: {name}"
  let table ← (declaration e).mapError (fun reason => s!"unsupported table {name}: {reason}")
  let rows ← (← snapshot.scan.rows e.root).mapM fun (key, fields) => do
    return (key, ← decode table key fields)
  selectRows table rows columns test order

end ImmutableSnapshot
end SqliteSession
