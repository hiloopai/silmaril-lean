module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.Defs

/-! An optional logical parent-key witness for a resolved FK binding. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.Binding

open Silmaril.SQLite.Relational.Resolved (Language Table ColumnKey Ordered)

variable {n : Nat} {L : Language} {E : Type}

/-- For each key position, find its first FK declaration slot. An absent
position gives `wanted.length`. A successful binding excludes this case. -/
def keySlots (key wanted : List (Fin n)) : List Nat :=
  key.map (fun i => wanted.idxOf i)

/-- Pairs remain in FK order. The key retains its own order, effective
collations and directions. It carries no index identity or storage root. -/
structure KeyBinding (c p : Table L) where
  pairs : List (Pair c p)
  key : ColumnKey p.width

namespace KeyBinding

def parentPositions {c p : Table L} (b : KeyBinding c p) : List (Fin p.width) :=
  (b.pairs.map Prod.snd).map (·.value)

/-- Entry `i` is the slot in `pairs` for term `i` of `key`. The first
component of that pair gives the actual child column. -/
def order {c p : Table L} (b : KeyBinding c p) : List Nat :=
  keySlots b.key.positions.columns b.parentPositions

/-- Recover a witness after binding. Candidate enumeration does not model
SQLite's priority among competing indexes. -/
def witness? (p : Table L) (names : Option (Key String))
    (terms : List (Ordered (Fin p.width))) : Option (ColumnKey p.width) :=
  match names with
  | none => p.primaryKey?
  | some _ =>
    let wanted := terms.map (·.value)
    (candidates p).find? fun k => eligible p k wanted

def IsWitness (p : Table L) (names : Option (Key String))
    (terms : List (Ordered (Fin p.width))) (key : ColumnKey p.width) : Prop :=
  match names with
  | none => p.primaryKey? = some key ∧ terms = key.columns
  | some _ => key ∈ candidates p ∧ eligible p key (terms.map (·.value)) = true

/-- These properties concern the witness and its slot mapping. Name and
child binding follow separately by erasure to `bind?`. -/
structure Valid {c p : Table L} (b : KeyBinding c p) (names : Option (Key String)) : Prop where
  witness : IsWitness p names (b.pairs.map Prod.snd) b.key
  distinct : b.key.positions.columns.Nodup
  permutation : b.order.Perm (List.range b.pairs.length)
  reconstruct : b.order.map (fun j => b.parentPositions[j]?) = b.key.positions.columns.map some
  ordered : b.key.positions.columns = b.parentPositions → b.order = List.range b.pairs.length

end KeyBinding

/-- Extend a successful `bind?` with an eligible logical key. A physical
consumer must prove which key and root SQLite selected or refuse ambiguity. -/
def bindWithKey? (src : TableSchema Affinity E) (c p : Table L) (child : Key src.Index)
    (names : Option (Key String)) : Option (KeyBinding c p) := do
  let pairs ← bind? src c p child names
  let k ← KeyBinding.witness? p names (pairs.map Prod.snd)
  return ⟨pairs, k⟩

end Silmaril.SQLite.Relational.ForeignKey.Binding
