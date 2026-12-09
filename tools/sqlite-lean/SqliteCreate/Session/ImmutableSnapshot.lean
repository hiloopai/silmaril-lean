module

public import SqliteCreate.Session.ImmutableSchema
public import Silmaril.Formats.Sqlite.Record.Defs

/-! A logical reader for one immutable database image. Opening reads only
sqlite_schema. Unsupported objects stay visible there, and selecting one
fails explicitly. There is no writable session or persistence operation. -/

namespace SqliteSession

open Silmaril.Formats.Sqlite
open Silmaril.Machine.SQLite.VirtualMachine.Writable (Row Rows)

namespace ImmutableSnapshot

/-- A pure cursor bound to one image. Each start must enumerate the requested
root completely in ascending rowid order, or report an error. -/
public structure Scan (C : Type) where
  image : File.Image
  start : Nat → Except String C
  next : C → Except String (Option (Int64 × Record.Parsed × C))

/-- Bind an opener which takes an explicit image, with limits supplied
by the caller. Only the physical error type is erased. -/
public def Scan.ofCursor {C E : Type} [Repr E] (image : File.Image)
    (start : File.Image → Nat → Except E C)
    (next : C → Except E (Option (Int64 × Record.Parsed × C))) : Scan C where
  image := image
  start root := (start image root).mapError reprStr
  next cursor := (next cursor).mapError reprStr

-- Decode each record before advancing. The reversed accumulator also
-- supplies the preceding key for the independent order check.
private def Scan.drain {C : Type} (scan : Scan C) (root : Nat) :
    Nat → C → Rows → Except String Rows
  | 0, _, _ => .error "rowid scan exceeded image size"
  | n+1, cursor, acc => do
    let some (key, record, cursor') ← scan.next cursor | return acc.reverse
    if acc.head?.any (·.1 >= key.toInt) then throw s!"out-of-order rowid in root {root}"
    let some fields := record.values? scan.image.header.encoding
      | throw s!"invalid record in root {root} at rowid {key}"
    scan.drain root n cursor' ((key.toInt, fields.toList) :: acc)

private def Scan.rows {C : Type} (scan : Scan C) (root : Nat) : Except String Rows := do
  -- Every cell takes at least one byte. Allow one extra step for EOF.
  scan.drain root (scan.image.source.length + 1) (← scan.start root) []

private structure Entry where
  kind : String
  name : String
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
  return ⟨kind, name, root, sql⟩

end ImmutableSnapshot

public structure ImmutableSnapshot (C : Type) where
  private mk ::
  private scan : ImmutableSnapshot.Scan C
  private schema : Rows
  private objects : List ImmutableSnapshot.Entry

namespace ImmutableSnapshot

/-- Keep the exact schema rowids, SQL (including NULL) and physical roots. -/
public def «open» {C : Type} (scan : Scan C) : Except String (ImmutableSnapshot C) := do
  let schema ← scan.rows 1
  let objects ← schema.mapM fun (_, row) => entry scan.image row
  let names := objects.map fun e => (e.kind == "trigger", e.name.toLower)
  unless names.Nodup do throw "duplicate sqlite_schema name"
  let roots : List Nat := objects.filterMap fun e => if e.root == 0 then none else some e.root
  unless roots.Nodup do throw "duplicate sqlite_schema root"
  return ⟨scan, schema, objects⟩

/-- Open the catalog with an image-bound opener and its matching cursor step.
The caller must bind start to this same clean image, including any limits. -/
public def ofImage {C E : Type} [Repr E] (image : File.Image)
    (start : Nat → Except E C)
    (next : C → Except E (Option (Int64 × Record.Parsed × C))) :
    Except String (ImmutableSnapshot C) :=
  «open» (.ofCursor image (fun _ => start) next)

/-- Parse the bytes once and supply that very image to each root opener. -/
public def ofBytes {C E : Type} [Repr E] (bytes : Silmaril.Formats.Bytes)
    (start : File.Image → Nat → Except E C)
    (next : C → Except E (Option (Int64 × Record.Parsed × C))) :
    Except String (ImmutableSnapshot C) :=
  match File.parse? bytes with
  | none => .error "invalid SQLite image"
  | some image => ofImage image (start image) next

public theorem ofBytes_eq_ofImage {C E : Type} [Repr E] {bytes : Silmaril.Formats.Bytes}
    {image : File.Image} (h : File.parse? bytes = some image)
    (start : File.Image → Nat → Except E C)
    (next : C → Except E (Option (Int64 × Record.Parsed × C))) :
    ofBytes bytes start next = ofImage image (start image) next := by
  rw [ofBytes, h]

private def schemaTable (rows : Rows) : LogicalTable :=
  let names := ["type", "name", "tbl_name", "rootpage", "sql"]
  let cols := names.map fun name =>
    (⟨name, some (if name == "rootpage" then "INT" else "TEXT"), false, false⟩ : Column)
  let info := names.map fun name =>
    ({ affinity := if name == "rootpage" then .integer else .text } : LogicalColumn)
  ⟨⟨"sqlite_schema", 1, cols, false⟩, info, rows⟩

private def decodeTable {C : Type} (snapshot : ImmutableSnapshot C) (e : Entry) :
    Except String LogicalTable := do
  let name := e.name
  unless e.kind == "table" && e.root != 0 do throw s!"unsupported {e.kind}: {name}"
  let some sql := e.sql | throw s!"missing CREATE TABLE: {name}"
  let layout ← (ImmutableSchema.parse e.name e.root sql).mapError fun reason =>
    s!"unsupported table {name}: {reason}"
  let rows ← (← snapshot.scan.rows e.root).mapM fun (key, fields) => do
    return (key, ← layout.decode key fields)
  return ⟨layout.table, layout.info, rows⟩

/-- Success covers just this name, including the entire corresponding scan.
Other tables may still have unsupported declarations or damaged records. -/
public def readTable {C : Type} (snapshot : ImmutableSnapshot C) (name : String) :
    Except String LogicalTable := do
  if ["sqlite_schema", "sqlite_master"].contains name.toLower then
    return schemaTable snapshot.schema
  let some e := snapshot.objects.find? (fun e => e.kind != "trigger" && e.name.toLower == name.toLower)
    | throw s!"no such table: {name}"
  snapshot.decodeTable e

/-- All table roots must decode. Preserve indexes, views and triggers in
the schema rows. No partially populated catalog escapes a failed check. -/
public def materialize {C : Type} (snapshot : ImmutableSnapshot C) :
    Except String LogicalCatalog := do
  let tables ← (snapshot.objects.filter (·.kind == "table")).mapM snapshot.decodeTable
  return ⟨snapshot.schema, tables⟩

/-- SELECT only. The physical dependency ends at readTable. -/
public def query {C : Type} (snapshot : ImmutableSnapshot C) : Statement → Except String Result
  | .select name columns test order =>
    (snapshot.readTable name).bind fun t => t.select columns test order
  | _ => .error "immutable snapshot requires SELECT"

/-- Transfer the adapter's SELECT to a particular successful logical read.
This does not assume or prove agreement with a separate SQL evaluator. -/
public theorem query_of_readTable {C : Type} {snapshot : ImmutableSnapshot C}
    {name : String} {t : LogicalTable} (h : snapshot.readTable name = .ok t)
    (columns : Option (List String)) (test : Option KeyTest) (order : Option (String × Bool)) :
    snapshot.query (.select name columns test order) = t.select columns test order := by
  rw [query, h]
  rfl

end ImmutableSnapshot
end SqliteSession
