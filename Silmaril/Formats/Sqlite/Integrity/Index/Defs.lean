module
public import Silmaril.Formats.Sqlite.Integrity.Rows.Defs
public import Mathlib.Data.List.Lex

/-! # Table/index correspondence and UNIQUE

An index's expected contents are derived from the schema metadata and the
table rows alone: for each row, the indexed column values followed by the
rowid. Keys are integers and NULL (`Scalar`), so equality is exact: SQLite's
two-ULP floating-point tolerance and byte-exact checks of non-BINARY text do
not arise. The comparator, used only for UNIQUE and for format-level order,
is SQLite's record order restricted to these keys (NULL first,
lexicographic). Text, real and blob keys, collations, DESC and expression or
partial indexes are outside the scope. -/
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

/-- The entry-count check, in both profiles: an ordinary (non-partial) index
has exactly as many cells as its table. SQLite counts the cells of every
b-tree during the page checks (`nRow += nCell`, line 83713) and compares the
counts before the `if( !isQuick )` block ("wrong # of entries in index",
lines 147113–147139). Every index in scope is non-partial. -/
def IndexCountMatches (db : Database) (objects : List Object) (index : Object × IndexDef) : Prop :=
  ∀ table ∈ indexTable? objects index.1,
    (db.cellsAt .index index.1.row.rootPage).length = (tableRows db table).length

instance (db : Database) (objects : List Object) (index : Object × IndexDef) :
    Decidable (IndexCountMatches db objects index) := by
  unfold IndexCountMatches; infer_instance

/-- Per-row membership, full profile only: every row's expected entry is in
the index ("row … missing from index", line 147407). Stock SQLite finds the
entry by seeking, which relies on index order. This statement is membership
in the list of entries, so it agrees with stock on an ordered index
(`IndexOrdered`). Stock SQLite does not
scan the index for extra entries; with equal counts and distinct expected
entries, membership already forces multiset equality
(`indexCorresponds_of_count_membership`). -/
def IndexMembership (db : Database) (objects : List Object) (index : Object × IndexDef) : Prop :=
  ∀ entry ∈ expectedEntries db objects index, entry ∈ indexEntries db index

instance (db : Database) (objects : List Object) (index : Object × IndexDef) :
    Decidable (IndexMembership db objects index) := by
  unfold IndexMembership; infer_instance

/-- The index holds exactly the expected entries, as a multiset. A derived
notion: neither profile states it directly. -/
def IndexCorresponds (db : Database) (objects : List Object) (index : Object × IndexDef) : Prop :=
  (indexEntries db index).Perm (expectedEntries db objects index)

/-- Format correctness of index order: entries strictly ascend under the
restricted comparator. The file format requires it, but neither stock
pragma checks it directly (lookups merely rely on it), so it belongs to
neither profile. -/
def IndexOrdered (db : Database) (index : Object × IndexDef) : Prop :=
  (indexEntries db index).Pairwise (· < ·)

/-- Index order by comparing neighbours. -/
def indexOrderOk (db : Database) (index : Object × IndexDef) : Bool :=
  adjacentOk (fun a b => decide (a < b)) (indexEntries db index)

/-- A row's UNIQUE key: absent when any indexed column is NULL, since SQLite
treats NULLs as distinct. -/
def uniqueKey (columns : List Nat) (row : Row) : Option Key :=
  (keyOf columns row).filter fun key => key.all (· != ⊥)

def uniqueKeys (db : Database) (objects : List Object) (index : Object × IndexDef) : List Key :=
  match indexTable? objects index.1 with
  | some table => (tableRows db table).filterMap (uniqueKey index.2.columns)
  | none => []

/-- A UNIQUE index's table has no two rows with the same NULL-free key.
Stock SQLite checks this on the index instead. For each row it seeks the
row's entry and compares it with the next entry in b-tree order ("non-unique
entry in index", line 147468). That finds every duplicate only when duplicate
keys are adjacent, which holds when the index is ordered. So this statement
corresponds to the stock check when the index holds exactly the expected
entries (membership and counts, `IndexCorresponds`) and is in key order
(`IndexOrdered`). On an index out of order, stock can miss a duplicate that
this statement reports. -/
def UniqueHolds (db : Database) (objects : List Object) (index : Object × IndexDef) : Prop :=
  index.2.unique = true → (uniqueKeys db objects index).Nodup

/-- Uniqueness by sorting keys and comparing neighbours. The sort supplies
the order that stock SQLite takes from the index. -/
def uniqueOk (db : Database) (objects : List Object) (index : Object × IndexDef) : Bool :=
  !index.2.unique ||
    adjacentOk (fun a b => a != b)
      (sortBy (fun a b => decide (a ≤ b)) (uniqueKeys db objects index))

end Silmaril.Formats.Sqlite.Integrity
