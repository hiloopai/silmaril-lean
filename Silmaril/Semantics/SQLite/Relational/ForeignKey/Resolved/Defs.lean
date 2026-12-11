module

public import Silmaril.Semantics.SQLite.Relational.Schema.Resolved.Thms

/-! Resolve catalog foreign keys against the scoped SQLite schema. This
adapter is independent of the row store, timing policy and FK counters. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.Binding

open Silmaril.SQLite.Relational.Resolved (Language Table Schema nameKey ColumnKey Ordered)

variable {L : Language} {E : Type}

def table? (s : Schema L) (name : String) : Option (Table L) :=
  (s.relations.tables.map Prod.fst).find? fun t => nameKey t.name == nameKey name

def column? (t : Table L) (name : String) : Option (Fin t.width) :=
  (List.finRange t.width).find? fun i => nameKey (t.column i).name == nameKey name

/-- The primary key is also needed for aliases and WITHOUT ROWID, which
have no separate primary index. Preserve effective collations on all terms. -/
def candidates (t : Table L) : List (ColumnKey t.width) :=
  t.primaryKey?.toList ++ t.indexes.filterMap (·.uniqueColumnKey?)

def eligible (t : Table L) (key : ColumnKey t.width) (wanted : List (Fin t.width)) : Bool :=
  decide (key.positions.columns.Perm wanted) &&
    key.columns.all fun term => nameKey term.collation == nameKey (t.collation term.value)

/-- For implicit references SQLite selects the primary index even when it
overrides a declared collation. For explicit references check each candidate
before discarding index order and direction. -/
def parentTerms? (t : Table L) (names : Option (Key String)) :
    Option (List (Ordered (Fin t.width))) := do
  match names with
  | none => return (← t.primaryKey?).columns
  | some names =>
    let wanted ← names.columns.mapM (column? t)
    guard ((candidates t).any fun key => eligible t key wanted)
    return wanted.map fun i => ⟨i, t.collation i, .asc⟩

def Named (t : Table L) (ids : List (Fin t.width)) (names : List String) : Prop :=
  ids.map (fun i => nameKey (t.column i).name) = names.map nameKey

def ParentTarget (t : Table L) (names : Option (Key String))
    (terms : List (Ordered (Fin t.width))) : Prop :=
  match names with
  | none => ∃ pk, t.primaryKey? = some pk ∧ pk.columns = terms
  | some requested => ∃ ids, Named t ids requested.columns ∧
      (∃ key ∈ candidates t, key.positions.columns.Perm ids ∧
        ∀ k ∈ key.columns, nameKey k.collation = nameKey (t.collation k.value)) ∧
      ids.map (fun i => Ordered.mk i (t.collation i) .asc) = terms

abbrev Pair (child parent : Table L) := Fin child.width × Ordered (Fin parent.width)

/-- Resolve child IDs from the store schema via names, never a width cast.
The projections used for lookup are in FK order. -/
def bind? (source : TableSchema Affinity E) (child parent : Table L)
    (key : Key source.Index) (names : Option (Key String)) : Option (List (Pair child parent)) := do
  let children ← (key.columns.map source.name).mapM (column? child)
  let terms ← parentTerms? parent names
  guard (children.length == terms.length && decide (terms.map (·.value)).Nodup)
  return children.zip terms

structure Bound (L : Language) where
  child : Table L
  parent : Table L
  pairs : List (Pair child parent)

def lookup? (s : Schema L) (source : TableSchema Affinity E) (childName : String)
    (key : Key source.Index) (parentName : String) (names : Option (Key String)) :
    Option (Bound L) := do
  let child ← table? s childName
  let parent ← table? s parentName
  let pairs ← bind? source child parent key names
  return ⟨child, parent, pairs⟩

/-- The existing store declarations have explicit parent names. The slot
indexes that list and does not purport to compute a PRAGMA diagnostic id. -/
def fromCatalog? (s : Schema L) (catalog : Catalog Affinity E) (name : String) (slot : Nat) :
    Option (Bound L) := do
  let source ← catalog.tables name
  let fk ← source.foreignKeys[slot]?
  lookup? s source name fk.child fk.parentTable (some fk.parentColumns)

/-- Inputs to a directional row lookup. Getters use resolved positions.
Parent-to-child scans can require a different comparison. -/
def Bound.compare {C P V R : Type} (b : Bound L)
    (childGet : C → Fin b.child.width → V) (parentGet : P → Fin b.parent.width → V)
    (eq : DeclaredColumnType Affinity b.parent.mode → Option String → V → V → R)
    (c : C) (p : P) (k : Pair b.child b.parent) : R :=
  eq (b.parent.column k.2.value).type (some k.2.collation)
    (childGet c k.1) (parentGet p k.2.value)

end Silmaril.SQLite.Relational.ForeignKey.Binding
