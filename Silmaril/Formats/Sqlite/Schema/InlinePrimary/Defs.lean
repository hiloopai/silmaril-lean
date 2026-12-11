module

public import Silmaril.Formats.Sqlite.File.LeafCatalog.Defs
public import Silmaril.Semantics.SQLite.Relational.Schema.Resolved.Defs

/-! Elaborate a single inline primary key in a canonical STRICT catalog
declaration. Only the ordered column declarations are candidate inputs. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Schema.InlinePrimary

open Silmaril.SQLite.Relational (Column Affinity)
open Silmaril.SQLite.Relational.Resolved
open Integrity (SchemaRow)

abbrev Columns := List (Column Affinity .strict)

/-- The three source facts missing from an alias-only read layout. -/
structure Inline (n : Nat) where
  position : Fin n
  direction : Direction
  tree : TreeKind
  deriving DecidableEq, Repr

variable {n : Nat}

def Inline.key (p : Inline n) : ColumnKey n :=
  ⟨⟨p.position, "binary", p.direction⟩, []⟩

def Inline.layout (cols : Columns) (p : Inline cols.length) : Layout cols.length :=
  match p.tree with
  | .index => .withoutRowid p.key
  | .table =>
    if (cols.get p.position).type.canAliasRowId = true ∧ p.direction = .asc then
      .alias p.position .ordinary
    else .rowid (some ⟨0, p.key⟩)

/-- Bare PRIMARY KEY means ASC. The profile has no other constraint
index, so an indexed rowid primary key occupies the first slot. -/
def Inline.sql (name : String) (cols : Columns) (p : Inline cols.length) : String :=
  let terms := (List.finRange cols.length).map fun i =>
    let c := cols.get i
    let .strict ty := c.type
    let base := File.LeafCatalog.Column.sql ⟨c.name, ty, c.notNull, false⟩
    if i = p.position then
      base ++ (if p.direction = .asc then " PRIMARY KEY" else " PRIMARY KEY DESC")
    else base
  "CREATE TABLE \"" ++ name ++ "\"(" ++ String.intercalate ", " terms ++ ") STRICT" ++
    (if p.tree = .index then ", WITHOUT ROWID" else "")

def alternatives (n : Nat) : List (Inline n) :=
  (List.finRange n).flatMap fun i =>
    [⟨i, .asc, .table⟩, ⟨i, .desc, .table⟩, ⟨i, .asc, .index⟩, ⟨i, .desc, .index⟩]

def matching (row : SchemaRow) (cols : Columns) : List (Inline cols.length) :=
  (alternatives cols.length).filter fun p => p.sql row.name cols = row.sql

/-- Indexed by the original row, including SQL and root. No physical
root, sibling catalog entry or complete database is certified here. -/
structure Elaboration (format : Nat) (row : SchemaRow) (cols : Columns) where
  modern : format = 4
  owner : row.type = "table" ∧ row.tableName = row.name ∧ 1 < row.rootPage
  ordinary : File.LeafCatalog.identifier row.name = true ∧ reserved row.name = false
  plain : ∀ i, File.LeafCatalog.identifier (cols.get i).name = true ∧ (cols.get i).collation = none
  names : Function.Injective (fun i => nameKey (cols.get i).name)
  primary : Inline cols.length
  sole : matching row cols = [primary]

inductive Stop where
  | format | owner | columns | declaration | ambiguous
  deriving DecidableEq, Repr

/-- Use a finite search over positions, directions and storage. The
caller supplies no PK choice. Whole-text equality excludes extra clauses. -/
def elaborate (format : Nat) (row : SchemaRow) (cols : Columns) :
    Except Stop (Elaboration format row cols) := do
  if hf : format = 4 then
    if ho : (row.type = "table" ∧ row.tableName = row.name ∧ 1 < row.rootPage) ∧
        File.LeafCatalog.identifier row.name = true ∧ reserved row.name = false then
      if hc : (∀ i, File.LeafCatalog.identifier (cols.get i).name = true ∧
          (cols.get i).collation = none) ∧
          (∀ i j, nameKey (cols.get i).name = nameKey (cols.get j).name → i = j) then
        match h : matching row cols with
        | [p] => return ⟨hf, ho.1, ho.2, hc.1, hc.2, p, h⟩
        | [] => throw .declaration
        | _ => throw .ambiguous
      else throw .columns
    else throw .owner
  else throw .format

variable {format : Nat} {row : SchemaRow} {cols : Columns}

@[implicit_reducible] def Elaboration.table (e : Elaboration format row cols) (L : Language) : Table L where
  name := row.name
  mode := .strict
  width := cols.length
  column := cols.get
  source _ := .supplied none
  layout := e.primary.layout cols

/-- The ordinary table fragment and its implied primary entries. This
does not assert that the fragment exhausts the catalog. -/
def Elaboration.fragment (e : Elaboration format row cols) (L : Language) :
    Silmaril.SQLite.Relational.Resolved.Schema L where
  relations := { tables := [(e.table L, .ordinary)] }

end Silmaril.Formats.Sqlite.Schema.InlinePrimary
