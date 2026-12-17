module

public import Silmaril.Semantics.SQLite.Relational.Catalog.Thms
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Control

/-! FK adapter for normalized names in one SQLite database. Table keys
inherit column collations. External index metadata is checked separately. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey

open Silmaril.Relational.ForeignKey (Relation Edge)

variable {V A E I : Type}

/-- 'none' denotes REFERENCES table without a column list. -/
structure Declaration (I : Type) where
  child : Key I
  parentTable : String
  parentColumns : Option (Key String) := none
  policy : Policy := {}

def explicit (key : ForeignKey I) (policy : Policy := {}) : Declaration I :=
  ⟨key.child, key.parentTable, some key.parentColumns, policy⟩

/-- Whole, unique, named-column index with the declared column collations.
Absent index collation denotes inheritance. Sort direction is immaterial. -/
def indexColumns (parent : TableSchema A E) (name : String) (idx : IndexDecl E) :
    Option (List parent.Index) := do
  guard (idx.table == name && idx.unique && idx.predicate.isNone)
  idx.columns.mapM fun col => do
    let .column n := col.term | none
    let i ← parent.findColumn n
    let declared := (parent.column i).collation.getD "binary"
    guard ((col.collation.getD declared).toLower == declared.toLower)
    return i

def candidates (parent : TableSchema A E) (name : String) (indices : List (IndexDecl E)) :
    List (List parent.Index) :=
  (parent.primaryKey.toList ++ parent.uniqueKeys).map Key.columns ++
    indices.filterMap (indexColumns parent name)

/-- An omitted list must use the declared primary key in order. An explicit
list names every column of a single eligible key. -/
def Target (fk : Declaration I) (parent : TableSchema A E) (indices : List (IndexDecl E))
    (cols : List parent.Index) : Prop :=
  match fk.parentColumns with
  | none => ∃ pk, parent.primaryKey = some pk ∧ pk.columns = cols
  | some names => cols.map parent.name = names.columns ∧
      ∃ key ∈ candidates parent fk.parentTable indices, key.Perm cols

/-- Distinct parent positions only. Explicit references may permute a key,
but must cover one entire key. Only declared columns (including an INTEGER
PRIMARY KEY alias by its declared name) can be found by findColumn. -/
def resolve (fk : Declaration I) (parent : TableSchema A E) (indices : List (IndexDecl E)) :
    Option (List (I × parent.Index)) := do
  let cols ← match fk.parentColumns with
    | none => parent.primaryKey.map Key.columns
    | some names => do
      let requested ← names.columns.mapM parent.findColumn
      guard ((candidates parent fk.parentTable indices).any fun key => decide (key.Perm requested))
      pure requested
  guard (decide cols.Nodup && fk.child.columns.length == cols.length)
  return fk.child.columns.zip cols

/-- Schema predicate independent of row presence, PRAGMAs and DML timing.
External index witnesses must actually belong to the catalog. -/
def WellFormed (catalog : Catalog A E) (fk : Declaration I) : Prop :=
  ∃ parent names, catalog.tables fk.parentTable = some parent ∧
    (resolve fk parent (List.filterMap catalog.objects.indices names)).isSome = true

def SchemaValid (catalog : Catalog A E) : Prop :=
  ∀ name child, catalog.tables name = some child →
    ∀ key ∈ child.foreignKeys, WellFormed catalog (explicit key)

variable (model : ValueModel V A) (sem : TableSemantics V A E)
variable {child parent : TableSchema A E}

def relation (pairs : List (child.Index × parent.Index)) :
    Relation (TableRow model child) (TableRow model parent) (child.Index × parent.Index) where
  components := pairs
  childNull c k := model.isNull (c.get k.1)
  parentNull p k := model.isNull (p.get k.2)
  equal c p k := sem.foreignEqual (parent.kind k.2) (parent.column k.2).collation
    (c.get k.1) (p.get k.2)

def edge {DB : Type} (fk : Declaration child.Index) (pairs : List (child.Index × parent.Index))
    (children : DB → List (TableRow model child)) (parents : DB → List (TableRow model parent)) :
    Edge DB :=
  ⟨_, _, _, relation model sem pairs, children, parents, fk.policy.deferred⟩

structure Diagnostic where
  table : String
  rowId : Option Int64
  parent : String
  fkId : Nat
  deriving DecidableEq, Repr

/-- One edge of foreign_key_check. Supply all candidate index names and the
id from foreign_key_list. An absent table yields non-exempt violations, but
an existing parent with an ineligible key gives a mismatch ('none'). -/
def diagnostics (snap : Snapshot model sem) (indices : List String) (name : String)
    (table : CheckedTable model sem child) (fk : Declaration child.Index) (id : Nat) :
    Option (List Diagnostic) := do
  let bad ← match snap.tables fk.parentTable with
    | none => some (table.rows.filter fun c => !(fk.child.columns.any fun i => model.isNull (c.get i)))
    | some ⟨schema, parents⟩ => do
      let pairs ← resolve fk schema (indices.filterMap snap.objects.indices)
      pure ((relation model sem pairs).violations table.rows parents.rows)
  return bad.map fun c => ⟨name, c.rowId?, fk.parentTable, id⟩

end Silmaril.SQLite.Relational.ForeignKey
