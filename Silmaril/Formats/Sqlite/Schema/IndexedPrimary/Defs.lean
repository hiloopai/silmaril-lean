module

public import Silmaril.Formats.Sqlite.Schema.PrimaryRoles.Defs
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Report

/-! Content of a separately indexed STRICT integer primary key.
The two bound assemblies are the only sources of rows and index records. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Schema.IndexedPrimary

open Silmaril.SQLite.Relational.Resolved
open Integrity (Cell Key Row Scalar SchemaRow expectedEntry)
open Integrity.WholeImage (Snapshot indexKey? tableCells?)

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}
  {row : SchemaRow} {cols : InlinePrimary.Columns} {c : PrimaryDeclaration.Clause cols.length}
  {r : PrimaryDeclaration.Resolution s.free.image.header.schemaFormat row.name cols c}

/-- Passed only to indexKey? for width. IndexDef alone loses DESC. -/
def decoderSpec {fmt owner} (r : PrimaryDeclaration.Resolution fmt owner cols c) : Integrity.IndexDef :=
  ⟨PrimaryRoles.slot r, owner, r.key.columns.map (·.value.val), true⟩

def directions {n} (k : ColumnKey n) : List Direction := k.columns.map (·.direction)

def integerKey (cols : InlinePrimary.Columns) (k : ColumnKey cols.length) : Bool :=
  k.columns.all fun t =>
    match (cols.get t.value).type with
    | .strict .int | .strict .integer => true
    | _ => false

/-- No rowid alias or missing-column defaults in this fragment. -/
def ownerRow? (width : Nat) (cell : Cell) : Option Row := do
  let id ← cell.rowid
  guard (cell.record.length == width)
  return ⟨id, cell.record⟩

/-- Reuse the ascending scalar order. Negate in unbounded Int, including
at the signed 64-bit minimum. NULL is outside the accepted PK domain. -/
def orient : Direction → Scalar → Scalar
  | .asc, x => x
  | .desc, x => WithBot.map (fun z : Int => -z) x

/-- Only declared terms carry directions. Leave the trailing rowid untouched. -/
def orderKey : List Direction → Key → Key
  | d :: ds, x :: xs => orient d x :: orderKey ds xs
  | _, xs => xs

structure Decoded (b : PrimaryRoles.Binding s row r) where
  index : PrimaryRoles.Object s
  bound : b.companion = some index
  supported : integerKey cols r.key = true
  cells : List Cell
  owner : tableCells? b.owner.2.assembly = some cells
  rows : List Row
  shaped : cells.mapM (ownerRow? cols.length) = some rows
  expected : List Key
  projected : rows.mapM (expectedEntry (decoderSpec r).columns) = some expected
  actual : List Key
  entries : index.2.assembly.entries.mapM (indexKey? (decoderSpec r)) = some actual

inductive Stop where
  | noCompanion | keyType | ownerRecord | ownerShape | projection | indexRecord
  deriving DecidableEq, Repr

def inspect (b : PrimaryRoles.Binding s row r) : Except Stop (Decoded b) :=
  match hc : b.companion with
  | none => .error .noCompanion
  | some i =>
    if ht : integerKey cols r.key = true then
      match ho : tableCells? b.owner.2.assembly with
      | none => .error .ownerRecord
      | some cells =>
        match hr : cells.mapM (ownerRow? cols.length) with
        | none => .error .ownerShape
        | some rows =>
          match hp : rows.mapM (expectedEntry (decoderSpec r).columns) with
          | none => .error .projection
          | some expected =>
            match hi : i.2.assembly.entries.mapM (indexKey? (decoderSpec r)) with
            | none => .error .indexRecord
            | some actual => .ok ⟨i, hc, ht, cells, ho, rows, hr, expected, hp, actual, hi⟩
    else .error .keyType

/-- Equality counts occurrences of entire records. STRICT primary
uniqueness concerns just their non-NULL declared prefix. -/
structure Valid (dirs : List Direction) (expected actual : List Key) : Prop where
  covers : actual.Perm expected
  nonnull : ∀ k ∈ expected, ⊥ ∉ k
  unique : (expected.map List.dropLast).Nodup
  ordered : (actual.map (orderKey dirs)).Pairwise (· < ·)

def agrees (dirs : List Direction) (expected actual : List Key) : Bool :=
  decide (actual.Perm expected) &&
  decide (∀ k ∈ expected, ⊥ ∉ k) &&
  decide (expected.map List.dropLast).Nodup &&
  Integrity.adjacentOk (fun x y => decide (x < y)) (actual.map (orderKey dirs))

def check (b : PrimaryRoles.Binding s row r) : Except Stop Bool :=
  (inspect b).map fun x => agrees (directions r.key) x.expected x.actual

end Silmaril.Formats.Sqlite.Schema.IndexedPrimary
