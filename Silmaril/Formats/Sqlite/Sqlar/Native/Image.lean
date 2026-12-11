module

public import Silmaril.Formats.Sqlite.Sqlar.Native.Defs
public import Silmaril.Formats.Sqlite.BTree.Rowid.Defs
public import Silmaril.Formats.Sqlite.Integrity.Model.Defs
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs

/-! Immutable SQLAR reads. Only the catalog and archive roots are traversed.
The ownership check is partial. See `docs/projects/databases/sqlar-native.md`. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Sqlar.Native

open BTree.Rowid (Cursor)
open Integrity (SchemaRow)
open Integrity.Ownership (Frame Claims Diagnostic)

structure Batch where
  rows : List Slots
  pages : List Nat

/-- Complete scan in cursor order, retaining the EOF page claims. -/
inductive Drained : Cursor → List Slots → List Nat → Prop
  | eof (c : Cursor) (h : c.next = .ok none) : Drained c [] c.claimedPages
  | step {c next : Cursor} {id : Int64} {record : Record.Parsed} {fields : Array Value}
      {rows : List Slots} {pages : List Nat}
      (h : c.next = .ok (some (id, record, next))) (v : record.values? .utf8 = some fields)
      (tail : Drained next rows pages) : Drained c (fields.toList :: rows) pages

def drain? : Nat → Cursor → Option Batch
  | 0, _ => none
  | n+1, c =>
    match c.next with
    | .error _ => none
    | .ok none => some ⟨[], c.claimedPages⟩
    | .ok (some (_, record, next)) => do
      let fields ← record.values? .utf8
      let rest ← drain? n next
      return ⟨fields.toList :: rest.rows, rest.pages⟩

def limits : BTree.Rowid.Limits := { maxPayloadBytes := 16777216 + 8192 }

/-- One additional cursor step is reserved for EOF, even with a zero row budget. -/
def scanRows? (maxRows : Nat) (image : File.Image) (root : Nat) : Option Batch := do
  let c ← (BTree.Rowid.openCursor image root limits).toOption
  drain? (maxRows + 1) c

def scan? (image : File.Image) (root : Nat) : Option Batch :=
  scanRows? 1024 image root

/-- Restrict SQLAR to the two reference schemas. Token boundaries matter.
This matcher accepts only the unquoted DDL below, modulo ASCII case,
space/tab/CR/LF and line comments. -/
def schemaOK (sql : String) : Bool :=
  let lines := (sql.splitOn "\n").map fun s => (s.splitOn "--").headD ""
  let text := (String.intercalate " " lines).toLower.replace "\t" " " |>.replace "\r" " "
  let words := ((text.replace "(" " ( " |>.replace ")" " ) " |>.replace "," " , ").splitOn " ")
  words.filter (· != "") == ["create", "table", "sqlar", "(", "name", "text", "primary",
    "key", ",", "mode", "int", ",", "mtime", "int", ",", "sz", "int", ",", "data", "blob", ")"]

/-- The shared schema decoder requires TEXT SQL. Reserve the empty string
exclusively for the NULL SQL of an automatic index. -/
def object? (slots : Slots) : Option SchemaRow := do
  let obj ← match slots with
    | [.text "index", .text name, .text owner, .integer page, .null] => do
      guard (name.startsWith "sqlite_autoindex_" && page.toInt ≥ 2)
      pure ⟨"index", name, owner, page.toInt.toNat, ""⟩
    | _ => do
      let r ← SchemaRow.ofRecord? slots
      guard (!r.sql.isEmpty && !r.sql.contains '\x00')
      pure r
  guard (obj.rootPage ≥ 2 && !obj.name.isEmpty && !obj.tableName.isEmpty &&
    !obj.name.contains '\x00' && !obj.tableName.contains '\x00' &&
    (obj.type == "index" || (obj.type == "table" && obj.name == obj.tableName)))
  return obj

structure Catalog where
  table : SchemaRow
  index : SchemaRow
  other : List SchemaRow

def catalog? (rows : List Slots) : Option Catalog := do
  let objects ← rows.mapM object?
  guard (decide (objects.map fun o => o.name.toLower).Nodup)
  let owned := objects.filter fun o => o.tableName.toLower == "sqlar"
  guard (owned.length == 2)
  let table ← owned.find? fun o => o.type == "table" && o.name == "sqlar" && schemaOK o.sql
  let index ← owned.find? fun o => o.type == "index" && o.tableName == "sqlar" &&
    o.name == "sqlite_autoindex_sqlar_1" && o.sql.isEmpty
  return ⟨table, index, objects.filter fun o => o.tableName.toLower != "sqlar"⟩

/-- Aggregate by root, including overflow. Only the page numbers are used
by the ownership bitmap. Untraversed trees contribute just their root. -/
def claims (schema data : Batch) (cat : Catalog) (free : File.Freelist) : Claims :=
  { trees := [⟨1, schema.pages.erase 1⟩, ⟨cat.table.rootPage, data.pages.erase cat.table.rootPage⟩] ++
      ((cat.index :: cat.other).map fun o => ⟨o.rootPage, []⟩)
    chains := [], freelist := .ofFile free }

def unseen : Diagnostic → Bool
  | .neverUsed _ => true
  | _ => false

/-- The only tolerated diagnostic is a page outside the partial observation. -/
def separated (f : Frame) (cs : Claims) : Bool :=
  (Integrity.Ownership.scan f cs).all unseen

def maxImage : Nat := 67108864

def supported (image : File.Image) : Bool :=
  image.source.length ≤ maxImage && image.header.pageCountValid &&
  image.pageCount == image.physicalPageCount && image.header.encoding == .utf8 &&
  image.header.schemaFormat == 4 && !image.header.autoVacuum && image.header.reserved == 0 &&
  image.header.freelistCount ≤ 1024 && image.header.readVersion == 1 && image.header.writeVersion == 1

def defaultCatalogLimit : Nat := 1024

/-- Change only the catalog row budget. All objects are still required for page claims. -/
def readWithCatalogLimit? (maxObjects : Nat) (bytes : Bytes) : Option Archive := do
  let image ← File.parse? bytes
  guard (supported image)
  let schema ← scanRows? maxObjects image 1
  let cat ← catalog? schema.rows
  let data ← scan? image cat.table.rootPage
  let free ← File.freelist? image
  guard (schema.pages.contains 1 && data.pages.contains cat.table.rootPage)
  guard (separated (.ofImage image) (claims schema data cat free))
  project? data.rows

def read? (bytes : Bytes) : Option Archive :=
  readWithCatalogLimit? defaultCatalogLimit bytes

/-- The scan observation describes steps through EOF, independently of fuel. -/
def ScannedRows (maxRows : Nat) (image : File.Image) (root : Nat) (b : Batch) : Prop :=
  ∃ c, BTree.Rowid.openCursor image root limits = .ok c ∧
    Drained c b.rows b.pages ∧ b.rows.length ≤ maxRows

def Scanned (image : File.Image) (root : Nat) (b : Batch) : Prop :=
  ScannedRows 1024 image root b

/-- Physical prerequisites for projecting these exact SQLite storage slots. -/
def SourceWithCatalogLimit (maxObjects : Nat) (bytes : Bytes) (rows : List Slots) : Prop :=
  ∃ image schema cat data free,
    File.parse? bytes = some image ∧ supported image ∧
    ScannedRows maxObjects image 1 schema ∧ catalog? schema.rows = some cat ∧
    Scanned image cat.table.rootPage data ∧ File.freelist? image = some free ∧
    1 ∈ schema.pages ∧ cat.table.rootPage ∈ data.pages ∧
    separated (.ofImage image) (claims schema data cat free) ∧ data.rows = rows

def Source (bytes : Bytes) (rows : List Slots) : Prop :=
  SourceWithCatalogLimit defaultCatalogLimit bytes rows

end Silmaril.Formats.Sqlite.Sqlar.Native
