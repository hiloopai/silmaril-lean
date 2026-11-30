module
public import Silmaril.Formats.Sqlite.Integrity.Rows.Defs
public import Mathlib.Data.List.Lex

/-! # Table/index correspondence and UNIQUE

An index's expected contents are derived from the schema metadata and the
table rows alone: for each row, the indexed column values followed by the
rowid. The comparator is SQLite's record order restricted to integers and NULL
(`Scalar`, NULL first) compared lexicographically; every index key of one
index has the same length, so this is the order SQLite's `OP_Found` and
`OP_IdxGT` use for these keys. Text, real and blob keys, collations, DESC and
expression or partial indexes are outside the scope. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity

abbrev Key := List Scalar

def keyOf (columns : List Nat) (row : Row) : Option Key :=
  columns.mapM fun i => row.values[i]?.bind Value.scalar?

/-- The index entry a row requires: its key followed by its rowid. -/
def expectedEntry (columns : List Nat) (row : Row) : Option Key :=
  (keyOf columns row).map (· ++ [(row.rowid.toInt : Scalar)])

/-- An index cell's record as a key, when every value is an integer or NULL. -/
def entryOf (record : List Value) : Option Key := record.mapM Value.scalar?

def expectedEntries (db : Database) (objects : List Object) (index : Object × IndexDef) : List Key :=
  match indexTable? objects index.1 with
  | some table => (tableRows db table).filterMap (expectedEntry index.2.columns)
  | none => []

/-- The index's entries in cell-pointer order. -/
def indexEntries (db : Database) (index : Object × IndexDef) : List Key :=
  (db.cellsAt .index index.1.row.rootPage).filterMap fun cell => entryOf cell.record

/-- The values an index reads are in the supported domain. -/
def KeysSupported (db : Database) (objects : List Object) (index : Object × IndexDef) : Prop :=
  (∀ table ∈ indexTable? objects index.1, ∀ row ∈ tableRows db table,
    keyOf index.2.columns row ≠ none) ∧
  ∀ cell ∈ db.cellsAt .index index.1.row.rootPage, entryOf cell.record ≠ none

instance (db : Database) (objects : List Object) (index : Object × IndexDef) :
    Decidable (KeysSupported db objects index) := by
  unfold KeysSupported; infer_instance

/-- Correspondence: the index holds exactly the expected entries (as a
multiset: no row missing, no extra entry, the right count), in strictly
ascending order. The order is the semantic part; the physical index-leaf
layout is checked with the other pages. -/
def IndexCorresponds (db : Database) (objects : List Object) (index : Object × IndexDef) : Prop :=
  (indexEntries db index).Perm (expectedEntries db objects index) ∧
    (indexEntries db index).Pairwise (· < ·)

/-- Correspondence by sorting the expected entries and comparing. -/
def indexOk (db : Database) (objects : List Object) (index : Object × IndexDef) : Bool :=
  let entries := indexEntries db index
  entries == sortBy (fun a b => decide (a ≤ b)) (expectedEntries db objects index) &&
    adjacentOk (fun a b => decide (a < b)) entries

/-- A row's UNIQUE key: absent when any indexed column is NULL, since SQLite
treats NULLs as distinct. -/
def uniqueKey (columns : List Nat) (row : Row) : Option Key :=
  (keyOf columns row).filter fun key => key.all (· != ⊥)

def uniqueKeys (db : Database) (objects : List Object) (index : Object × IndexDef) : List Key :=
  match indexTable? objects index.1 with
  | some table => (tableRows db table).filterMap (uniqueKey index.2.columns)
  | none => []

/-- A UNIQUE index's table has no two rows with the same NULL-free key. -/
def UniqueHolds (db : Database) (objects : List Object) (index : Object × IndexDef) : Prop :=
  index.2.unique = true → (uniqueKeys db objects index).Nodup

/-- Uniqueness by sorting keys and comparing neighbours, as SQLite compares
each entry with the next. -/
def uniqueOk (db : Database) (objects : List Object) (index : Object × IndexDef) : Bool :=
  !index.2.unique ||
    adjacentOk (fun a b => a != b)
      (sortBy (fun a b => decide (a ≤ b)) (uniqueKeys db objects index))

end Silmaril.Formats.Sqlite.Integrity
