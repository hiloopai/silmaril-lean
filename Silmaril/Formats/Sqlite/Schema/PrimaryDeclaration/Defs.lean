module

public import Silmaril.Formats.Sqlite.Schema.InlinePrimary.Defs

/-! Structural elaboration of one primary declaration. Catalog provenance is
a separate obligation indexed by the exact stored row. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration

open Silmaril.SQLite.Relational (Key)
open Silmaril.SQLite.Relational.Resolved
open InlinePrimary (Columns Inline)

/-- Column syntax is attached to one declaration position. A table
constraint has its own nonempty, ordered list of named terms. -/
inductive Clause (n : Nat) where
  | onColumn (pk : Inline n)
  | onTable (tree : TreeKind) (terms : Key (Ordered String))

variable {fmt : Nat} {owner : String} {cols : Columns} {c : Clause cols.length}

def Clause.tree {n : Nat} : Clause n → TreeKind
  | .onColumn p => p.tree
  | .onTable kind _ => kind

def Clause.terms (cols : Columns) : Clause cols.length → Key (Ordered String)
  | .onColumn p => ⟨⟨(cols.get p.position).name, "binary", p.direction⟩, []⟩
  | .onTable _ terms => terms

/-- Inline DESC is the exception to the single-INTEGER alias rule. -/
def Clause.allowsAlias {n : Nat} : Clause n → Bool
  | .onColumn p => p.direction == .asc
  | .onTable .. => true

def term? (cols : Columns) (term : Ordered String) : Option (Ordered (Fin cols.length)) := do
  let i ← (List.finRange cols.length).find? fun i => nameKey (cols.get i).name == nameKey term.value
  return ⟨i, term.collation, term.direction⟩

def Binds (cols : Columns) (x : Ordered String) (y : Ordered (Fin cols.length)) : Prop :=
  (∀ i, nameKey (cols.get i).name = nameKey x.value ↔ i = y.value) ∧
    y.collation = x.collation ∧ y.direction = x.direction

def Clause.key? (cols : Columns) : Clause cols.length → Option (ColumnKey cols.length)
  | .onColumn p => some p.key
  | .onTable _ xs => do
    return ⟨← term? cols xs.first, ← xs.rest.mapM (term? cols)⟩

/-- A structural result alone makes no assertion about any SQL string. -/
structure Resolution (fmt : Nat) (owner : String) (cols : Columns) (c : Clause cols.length) where
  modern : fmt = 4
  ordinary : File.LeafCatalog.identifier owner = true ∧ reserved owner = false
  plain : ∀ i, File.LeafCatalog.identifier (cols.get i).name = true ∧ (cols.get i).collation = none
  names : Function.Injective (fun i => nameKey (cols.get i).name)
  key : ColumnKey cols.length
  resolved : c.key? cols = some key
  binary : ∀ t ∈ key.columns, t.collation = "binary"
  distinct : key.positions.columns.Nodup

inductive Stop where
  | format | owner | columns | unknownColumn | collation | repeatedColumn
  deriving DecidableEq, Repr

def resolve (fmt : Nat) (owner : String) (cols : Columns) (c : Clause cols.length) :
    Except Stop (Resolution fmt owner cols c) := do
  if hf : fmt ≠ 4 then throw .format else
  if ho : ¬ (File.LeafCatalog.identifier owner = true ∧ reserved owner = false) then throw .owner else
  if hc : ¬ ((∀ i, File.LeafCatalog.identifier (cols.get i).name = true ∧ (cols.get i).collation = none) ∧
      (∀ i j, nameKey (cols.get i).name = nameKey (cols.get j).name → i = j)) then throw .columns else
  match h : c.key? cols with
  | none => throw .unknownColumn
  | some k =>
    if hb : ∀ t ∈ k.columns, t.collation = "binary" then
      if hd : k.positions.columns.Nodup then
        return ⟨not_not.mp hf, not_not.mp ho, (not_not.mp hc).1, (not_not.mp hc).2, k, h, hb, hd⟩
      else throw .repeatedColumn
    else throw .collation

namespace Resolution
variable (r : Resolution fmt owner cols c)

def AliasEligible : Prop :=
  r.key.rest = [] ∧ (cols.get r.key.first.value).type.canAliasRowId = true ∧ c.allowsAlias = true

instance : Decidable r.AliasEligible := by unfold AliasEligible; infer_instance

def layout : Layout cols.length :=
  match c.tree with
  | .index => .withoutRowid r.key
  | .table =>
    if r.AliasEligible then .alias r.key.first.value .ordinary
    else .rowid (some ⟨0, r.key⟩)

@[implicit_reducible] def table (L : Language) : Table L where
  name := owner
  mode := .strict
  width := cols.length
  column := cols.get
  source _ := .supplied none
  layout := r.layout

end Resolution

/-- No constructor accepts a guessed declaration paired with SQL. The
existing exact inline checker is currently the sole source of evidence. -/
inductive CatalogEvidence (fmt : Nat) (row : Integrity.SchemaRow) (cols : Columns) :
    Clause cols.length → Prop where
  | inlineKey (e : InlinePrimary.Elaboration fmt row cols) :
      CatalogEvidence fmt row cols (.onColumn e.primary)

def ofInline {row : Integrity.SchemaRow} (e : InlinePrimary.Elaboration fmt row cols) :
    Resolution fmt row.name cols (.onColumn e.primary) where
  modern := e.modern
  ordinary := e.ordinary
  plain := e.plain
  names := e.names
  key := e.primary.key
  resolved := rfl
  binary := by simp [Inline.key, Key.columns]
  distinct := by simp [Inline.key, ColumnKey.positions, Key.columns]

end Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration
