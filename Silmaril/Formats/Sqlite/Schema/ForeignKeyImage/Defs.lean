module

public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Defs
public import Silmaril.Semantics.SQLite.Relational.Schema.ForeignKeySource.Defs

/-! Read-only consumer of the whole-image forest for the exact c(k) → p(id)
profile. Neither a policy nor a row population is a caller input. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Schema.ForeignKeyImage

open Integrity (Cell SchemaRow)
open Integrity.WholeImage (Snapshot ReadTree tableCells?)
open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey Resolved

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits}

abbrev Object (s : Snapshot file limits) := Cell × ReadTree s.free.image limits

/-- The catalog name and owner must both identify this ordinary table.
The root in the record must be the root of the attached tree. -/
abbrev Named {s : Snapshot file limits} (obj : Object s) (name sql : String) : Prop :=
  obj.1.Decoded ∧ obj.2.assembly.family = .table ∧ 1 < obj.2.assembly.root ∧
    SchemaRow.ofRecord? obj.1.record =
      some ⟨"table", name, name, obj.2.assembly.root, sql⟩

structure Catalog (s : Snapshot file limits) where
  c : Object s
  p : Object s
  cSQL : String
  pSQL : String
  child : Named c "c" cSQL
  parent : Named p "p" pSQL
  distinct : c.2.assembly.root ≠ p.2.assembly.root
  complete : s.forest.objects.Perm [c, p]

/-- Binary name order. An automatic index with NULL SQL is never omitted. -/
def Catalog.sources {s : Snapshot file limits} (k : Catalog s) : ForeignKeySource.Sources :=
  [("c", some k.cSQL), ("p", some k.pSQL)]

def order? (s : Snapshot file limits) (c p : Object s)
    (all : s.forest.objects.Perm [c, p]) : Option (Catalog s) := do
  let x ← SchemaRow.ofRecord? c.1.record
  let y ← SchemaRow.ofRecord? p.1.record
  if h : Named c "c" x.sql ∧ Named p "p" y.sql ∧ c.2.assembly.root ≠ p.2.assembly.root then
    some ⟨c, p, x.sql, y.sql, h.1, h.2.1, h.2.2, all⟩
  else none

def catalog? (s : Snapshot file limits) : Option (Catalog s) :=
  match h : s.forest.objects with
  | [a, b] =>
    order? s a b (h ▸ .refl _) <|> order? s b a (h ▸ .swap ..)
  | _ => none

/-- Match the entire physical slot list, including SQL NULL. -/
def child? (cell : Cell) : Option IntegerWrites.Child :=
  match cell.rowid, cell.fields with
  | some id, [some .null] => some (IntegerWrites.childRow id none)
  | some id, [some (.integer v)] => some (IntegerWrites.childRow id (some v))
  | _, _ => none

/-- The named INTEGER PRIMARY KEY is the signed rowid. Its record slot
must be NULL even though the logical value is non-NULL. -/
def parent? (cell : Cell) : Option IntegerWrites.Parent :=
  match cell.rowid, cell.fields with
  | some id, [some .null] => some (IntegerWrites.parentRow id)
  | _, _ => none

def store? {s : Snapshot file limits} (k : Catalog s) : Option IntegerWrites.Store := do
  let cs ← tableCells? k.c.2.assembly
  let ps ← tableCells? k.p.2.assembly
  let children ← cs.mapM child?
  let parents ← ps.mapM parent?
  let c ← CheckedTable.check (sem := IntegerWrites.sem) children
  let p ← CheckedTable.check (sem := IntegerWrites.sem) parents
  return ⟨c, p⟩

variable {L : Resolved.Language}

/-- Evidence of one catalog, one source recognition and both populations.
The resolved metadata is supplied and checked by the existing editor. -/
structure Bound (s : Snapshot file limits) (schema : Resolved.Schema L) where
  catalog : Catalog s
  collected : catalog? s = some catalog
  declarations : BoundWrites.Declarations
  recognized : ForeignKeySource.declarations? catalog.sources = some declarations
  ready : BoundWrites.Ready schema declarations
  db : IntegerWrites.Store
  populated : store? catalog = some db

/-- Call after physical admission. Refusal is distinct from an admitted
store with foreign-key violations. No connection settings are inferred. -/
def inspect? (s : Snapshot file limits) (schema : Resolved.Schema L) : Option (Bound s schema) :=
  match hc : catalog? s with
  | none => none
  | some k =>
    match hd : ForeignKeySource.declarations? k.sources with
    | none => none
    | some ds => do
      let r ← BoundWrites.prepare? schema ds
      match hp : store? k with
      | none => none
      | some db => some ⟨k, hc, ds, hd, r, db, hp⟩

end Silmaril.Formats.Sqlite.Schema.ForeignKeyImage
