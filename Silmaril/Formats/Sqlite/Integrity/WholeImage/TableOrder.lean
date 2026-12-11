module
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Defs
public import Silmaril.Formats.Sqlite.Integrity.Catalog.Defs

/-! Logical report order for a fresh main schema on pinned SQLite 3.54.1.
The forest and its ownership claims stay in catalog order. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.WholeImage.TableOrder

open BTree.Wire.Tree (Assembly)

abbrev Pair := TableDef × Assembly

def pairs (items : List (Object × Assembly)) : List Pair :=
  items.filterMap fun (obj, a) => obj.table?.map (·, a)

/-- Ordinary ASCII identifiers only. In particular, exclude internal tables
and implicit indexes and do not hash embedded NULs. -/
def ordinary (name : String) : Bool :=
  match name.toList with
  | [] => false
  | c :: cs =>
    (c.isAlpha || c == '_') && cs.all (fun x => x.isAlphanum || x == '_') &&
      !(name.toLower.startsWith "sqlite_")

/-- Traverse in schema rowid order. Tables stay available to every later
explicit index. The caller checks distinct names and coherence. -/
def owners : List String → List (Object × Assembly) → Bool
  | _, [] => true
  | available, (o, a) :: rest =>
    ordinary o.row.name && o.row.type == o.definition.typeName &&
    o.row.name == o.definition.name && o.row.tableName == o.definition.tableName &&
    o.row.rootPage > 1 && o.row.rootPage == a.root && !o.row.sql.isEmpty &&
    match o.definition with
    | .table t => owners (t.name :: available) rest
    | .index i => available.contains i.table && owners available rest

/-- The number of indexes is independent of the table count. SQLite's
pinned schema object limit includes the implicit root. -/
def supported (available : List String) (items : List (Object × Assembly)) : Bool :=
  items.length + 1 ≤ 10000000 && owners available items

/-- The ASCII branch of strHash, with unsigned 32-bit wrap. -/
def bucket (name : String) : Nat :=
  let h := name.toUTF8.foldl (fun (h : UInt32) b =>
    (h + (b.toUInt32 &&& 0xdf)) * 0x9e3779b1) 0
  h.toNat % 15

/-- The implicit root participates in the table hash under its historical name. -/
def slot (p : Option Pair) : Nat :=
  bucket (match p with | none => "sqlite_master" | some t => t.1.name)

/-- Prepend an empty bucket to the global list, or insert at the start
of an existing bucket. Bucket number does not determine traversal order. -/
def insert (xs : List (Option Pair)) (x : Option Pair) : List (Option Pair) :=
  let k := slot x
  let i := (xs.findIdx? fun y => slot y == k).getD 0
  xs.take i ++ x :: xs.drop i

/-- With three user tables the old list ends in sqlite_master. Reinsert
that list into 15 buckets before inserting the fourth and later tables. -/
def firstResize (ts : List Pair) : List (Option Pair) :=
  let old := (ts.take 3).reverse.map some ++ [none]
  (old ++ (ts.drop 3).map some).foldl insert []

/-- Input in catalog rowid order. The second resize starts at 30 user tables. -/
def order (items : List (Object × Assembly)) : Except Stop (List Pair) :=
  let n := (tablesOf (items.map Prod.fst)).length
  if n ≤ 3 then .ok (pairs items.reverse)
  else if n ≥ 30 then .error (.unsupported "schema hash order")
  else if supported [] items then .ok ((firstResize (pairs items)).filterMap id)
  else .error (.unsupported "schema hash profile")

end Silmaril.Formats.Sqlite.Integrity.WholeImage.TableOrder
