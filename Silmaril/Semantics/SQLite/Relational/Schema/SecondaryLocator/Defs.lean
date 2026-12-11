module

public import Silmaril.Semantics.SQLite.Relational.Schema.Resolved.Defs

/-! Primary-key positions in an explicit WITHOUT ROWID secondary record. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Resolved.SecondaryLocator

variable {L : Language} {n : Nat}

/-- Match effective collation names under ASCII folding. The directions can differ. -/
def identity (k : Ordered (Fin n)) : Fin n × List Char :=
  (k.value, nameKey k.collation)

/-- Either uniqueness, all terms in declaration order. -/
def columns? (idx : CreatedIndex L n) : Option (ColumnKey n) := do
  return ⟨← Term.asColumn? idx.terms.first, ← idx.terms.rest.mapM Term.asColumn?⟩

/-- The index position belongs to this owner. Constraint indexes are outside
this type. Require an already normalized primary key and an unconditional index. -/
structure Plan (t : Table L) (i : Fin t.created.length) where
  primary : ColumnKey t.width
  key : ColumnKey t.width
  clustered : t.layout = .withoutRowid primary
  full : t.created[i].predicate = none
  columns : columns? t.created[i] = some key
  distinct : (primary.columns.map identity).Nodup

def plan? (t : Table L) (i : Fin t.created.length) : Option (Plan t i) :=
  match hl : t.layout, hk : columns? t.created[i] with
  | .withoutRowid pk, some k =>
    if h : t.created[i].predicate.isNone ∧ (pk.columns.map identity).Nodup then
      some ⟨pk, k, hl, Option.isNone_iff_eq_none.mp h.1, hk, h.2⟩
    else none
  | _, _ => none

namespace Plan

variable {t : Table L} {i : Fin t.created.length} (p : Plan t i)

/-- Missing terms retain primary order, collation and direction. -/
def aux : List (Ordered (Fin t.width)) :=
  p.primary.columns.filter fun k => identity k ∉ p.key.columns.map identity

/-- Keep every explicit term, including repeats, before the auxiliary fields. -/
def fields : List (Ordered (Fin t.width)) := p.key.columns ++ p.aux

theorem covered (k : Ordered (Fin t.width)) (h : k ∈ p.primary.columns) :
    identity k ∈ p.fields.map identity := by
  rw [fields, List.map_append, List.mem_append]
  by_cases hit : identity k ∈ p.key.columns.map identity
  · exact .inl hit
  · exact .inr (List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨h, by simp [hit]⟩, rfl⟩)

/-- First matching record slot. Repeated matching fields are interchangeable
on a projection of one row. -/
def slot (j : Fin p.primary.columns.length) : Fin p.fields.length :=
  ⟨(p.fields.map identity).idxOf (identity (p.primary.columns.get j)),
    by simpa only [List.length_map] using List.idxOf_lt_length_of_mem (p.covered _ (List.get_mem _ j))⟩

/-- Gather the entire logical PK in primary order from an exact-width record. -/
def gather? {α : Type} (record : List α) : Option (List α) :=
  if h : p.fields.length = record.length then
    some (List.ofFn fun j => record.get (Fin.cast h (p.slot j)))
  else none

end Plan
end Silmaril.SQLite.Relational.Resolved.SecondaryLocator
