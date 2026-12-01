module

public import Init.Data.Array.Basic

/-! Indexed views of contiguous proc records. Keys count records from the beginning of the
file. A caller can wrap the same natural-number keys as virtual page numbers or PFNs. -/

@[expose] public section

namespace Silmaril.Formats.Linux.Pagemap

universe u v
variable {α : Type u} {β : Type v}

/-- Dense records starting at an absolute record key. -/
structure ListTable (α : Type u) where
  first : Nat
  records : List α
  deriving DecidableEq, Repr

namespace ListTable

/-- List lookup is linear in the distance from the first key. -/
def lookup (table : ListTable α) (key : Nat) : Option α :=
  if table.first ≤ key then table.records[key - table.first]? else none

/-- Project records to the entries a caller considers present, in increasing key order. -/
def sparseEntries (table : ListTable α) (present : α → Option β) : List (Nat × β) :=
  (table.records.zipIdx table.first).filterMap fun (record, key) =>
    (present record).map (key, ·)

end ListTable

/-- Dense records with constant-time array lookup in compiled code. -/
structure ArrayTable (α : Type u) where
  first : Nat
  records : Array α
  deriving DecidableEq, Repr

namespace ArrayTable

def ofList (table : ListTable α) : ArrayTable α := ⟨table.first, table.records.toArray⟩

def toList (table : ArrayTable α) : ListTable α := ⟨table.first, table.records.toList⟩

def lookup (table : ArrayTable α) (key : Nat) : Option α :=
  if table.first ≤ key then table.records[key - table.first]? else none

/-- The logical map of present records, with array lookup at its core. -/
def optionMap (table : ArrayTable α) (present : α → Option β) (key : Nat) : Option β :=
  (table.lookup key).bind present

end ArrayTable

/-- A binary search tree storing one record and its absolute key per node. -/
inductive RecordTree (α : Type u) where
  | empty
  | node (key : Nat) (value : α) (left right : RecordTree α)

namespace RecordTree

/-- Follow at most one child at each node. -/
def lookup (key : Nat) : RecordTree α → Option α
  | .empty => none
  | .node pivot value left right =>
    if key < pivot then left.lookup key
    else if pivot < key then right.lookup key
    else some value

/-- Maximum number of record nodes visited by a lookup path. -/
def height : RecordTree α → Nat
  | .empty => 0
  | .node _ _ left right => max left.height right.height + 1

/-- Internal builder. Split the array interval at its midpoint and store that record at the root.
The fuel bounds the height and makes construction reduce by structural recursion. -/
def build (table : ArrayTable α) : (fuel start count : Nat) → RecordTree α
  | 0, _, _ => .empty
  | fuel + 1, start, count =>
    if count = 0 then .empty else
      let half := count / 2
      let mid := start + half
      match table.records[mid]? with
      | none => .empty
      | some record =>
        .node (table.first + mid) record
          (build table fuel start half)
          (build table fuel (mid + 1) (count - half - 1))

end RecordTree

/-- A searchable table built by midpoint splitting. -/
structure TreeTable (α : Type u) where
  first : Nat
  tree : RecordTree α

namespace TreeTable

/-- One array access per record. Construction takes linear time in compiled code and
logarithmic stack depth. The tree stores no copy of the input array. -/
def ofArray (table : ArrayTable α) : TreeTable α :=
  ⟨table.first, RecordTree.build table (table.records.size.log2 + 1) 0 table.records.size⟩

def ofList (table : ListTable α) : TreeTable α := ofArray (ArrayTable.ofList table)

def lookup (table : TreeTable α) (key : Nat) : Option α := table.tree.lookup key

/-- In-order traversal in linear time. -/
def toList (table : TreeTable α) : ListTable α :=
  ⟨table.first, collect table.tree []⟩
where
  collect : RecordTree α → List α → List α
    | .empty, rest => rest
    | .node _ record left right, rest => collect left (record :: collect right rest)

def optionMap (table : TreeTable α) (present : α → Option β) (key : Nat) : Option β :=
  (table.lookup key).bind present

end TreeTable

end Silmaril.Formats.Linux.Pagemap
