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
def hashName (name : String) : Nat :=
  let h := name.toUTF8.foldl (fun (h : UInt32) b =>
    (h + (b.toUInt32 &&& 0xdf)) * 0x9e3779b1) 0
  h.toNat

def bucket (name : String) : Nat := hashName name % 15

/-- The implicit root participates in the table hash under its historical name. -/
def slotAt (size : Nat) (p : Option Pair) : Nat :=
  hashName (match p with | none => "sqlite_master" | some t => t.1.name) % size

def slot (p : Option Pair) : Nat := slotAt 15 p

/-- Prepend an empty bucket to the global list, or insert at the start
of an existing bucket. Bucket number does not determine traversal order. -/
def insertAt (size : Nat) (xs : List (Option Pair)) (x : Option Pair) : List (Option Pair) :=
  let k := slotAt size x
  let i := (xs.findIdx? fun y => slotAt size y == k).getD 0
  xs.take i ++ x :: xs.drop i

def insert := insertAt 15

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

/-- External assumption for a fresh main schema. At each attempted resize,
deny the request at these total counts (including root 1 and the incoming
table). Otherwise xSize / sizeof(bucket) must equal the requested size.
Neither the outcome nor the connection history is encoded in the file. -/
structure Allocation where
  denied : List Nat

def Allocation.success : Allocation := ⟨[]⟩

structure Traversal where
  size : Nat
  slots : List (Option Pair)

/-- SQLite 3.54.1 x86-64: 1024 byte soft limit and 16 byte buckets.
On a successful schema load 3 * count fits in unsigned int. -/
def request (size count : Nat) : Nat :=
  if 5 ≤ count ∧ size * 2 < count then min (count * 3) (1024 / 16) else size

/-- A denial retains the old state. The next insertion tries the growth
rule afresh. An equal capped request does not rebuild the list. -/
def resize (alloc : Allocation) (s : Traversal) : Traversal :=
  let count := s.slots.length + 1
  let size := request s.size count
  if size = s.size ∨ count ∈ alloc.denied then s
  else ⟨size, s.slots.foldl (insertAt size) []⟩

def advance (alloc : Allocation) (s : Traversal) (x : Option Pair) : Traversal :=
  let next := resize alloc s
  ⟨next.size, if next.size = 0 then x :: next.slots else insertAt next.size next.slots x⟩

/-- Before five total entries the global list is simply prepended.
Retain the implicit slot through every subsequent rebuild. -/
def traverse (alloc : Allocation) (ts : List Pair) : Traversal :=
  let initial := (ts.take 3).reverse.map some ++ [none]
  ((ts.drop 3).map some).foldl (advance alloc) ⟨0, initial⟩

/-- Omitting the schedule keeps the original contract. The opt-in path checks
the pinned MAX_SCHEMA (all objects, including root 1) on expansion. -/
def orderFor (allocation : Option Allocation) (items : List (Object × Assembly)) :
    Except Stop (List Pair) :=
  match allocation with
  | none => order items
  | some alloc =>
    let n := (tablesOf (items.map Prod.fst)).length
    if n ≤ 3 then .ok (pairs items.reverse)
    else if supported [] items then .ok ((traverse alloc (pairs items)).slots.filterMap id)
    else if n ≥ 30 ∧ items.length + 1 > 10000000 then .error (.unsupported "schema object limit")
    else .error (.unsupported "schema hash profile")

end Silmaril.Formats.Sqlite.Integrity.WholeImage.TableOrder
