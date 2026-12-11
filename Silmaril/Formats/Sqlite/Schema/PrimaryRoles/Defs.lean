module

public import Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Defs
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Defs

/-! Select primary roles from an already assembled forest and a checked
declaration. No SQL parsing, tree reading or index content checks. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Schema.PrimaryRoles

open Silmaril.SQLite.Relational.Resolved
open Integrity (Cell LeafKind SchemaRow)
open Integrity.WholeImage (Snapshot ReadTree)
open PrimaryDeclaration (CatalogEvidence Clause Resolution)

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits}

abbrev Object (s : Snapshot file limits) := Cell × ReadTree s.free.image limits

def family : TreeKind → LeafKind
  | .table => .table
  | .index => .index

def companionName? {n} (owner : String) : Layout n → Option String
  | .rowid (some idx) => some (idx.name owner)
  | _ => none

def named (name : String) (cell : Cell) : Bool :=
  match cell.record with
  | [_, .text n, _, _, _] => nameKey n == nameKey name
  | _ => false

/-- Look up the reserved first slot across the namespace so a wrong
owner or kind cannot hide it. This fragment has no UNIQUE constraints.
Other NULL-SQL or autoindex rows of the owner must also be accounted for.
Ordinary explicit indexes remain outside the primary roles. -/
def candidate (owner slot : String) (cell : Cell) : Bool :=
  named slot cell || match cell.record with
    | [.text "index", .text n, .text t, _, sql] =>
      nameKey t == nameKey owner &&
        (sql == .null || decide ("sqlite_autoindex_".toList <+: nameKey n))
    | _ => false

def others (s : Snapshot file limits) (name : String) : List (Object s) :=
  s.forest.objects.filter fun o => !named name o.1

/-- Signed root as decoded, complete NULL-SQL record and separate index tree. -/
structure IndexAt {s : Snapshot file limits} (row : SchemaRow) (name : String)
    (obj : Object s) (raw : Int64) : Prop where
  record : obj.1.record = [.text "index", .text name, .text row.name, .integer raw, .null]
  root : 1 < raw.toInt ∧ obj.2.assembly.root = raw.toInt.toNat
  family : obj.2.assembly.family = .index
  separate : obj.2.assembly.root ≠ row.rootPage

inductive Matches (s : Snapshot file limits) (row : SchemaRow) :
    Option String → Option (Object s) → Prop where
  | absent : Matches s row none none
  | present {name obj raw} : IndexAt (s := s) row name obj raw → Matches s row (some name) (some obj)

variable {row : SchemaRow} {cols : InlinePrimary.Columns} {c : Clause cols.length}

def slot {fmt owner} (r : Resolution fmt owner cols c) : String :=
  (ConstraintIndex.mk 0 r.key).name owner

structure Binding (s : Snapshot file limits) (row : SchemaRow)
    (r : Resolution s.free.image.header.schemaFormat row.name cols c) where
  source : CatalogEvidence s.free.image.header.schemaFormat row cols c
  owner : Object s
  selected : s.forest.objects.filter (fun o => named row.name o.1) = [owner]
  identity : SchemaRow.ofRecord? owner.1.record = some row
  root : owner.2.assembly.root = row.rootPage
  kind : owner.2.assembly.family = family r.layout.tree
  companion : Option (Object s)
  candidates : (others s row.name).filter (fun o => candidate row.name (slot r) o.1) = companion.toList
  roles : Matches s row (companionName? row.name r.layout) companion

variable {s : Snapshot file limits} {r : Resolution s.free.image.header.schemaFormat row.name cols c}

def Binding.objects (b : Binding s row r) : List (Object s) :=
  b.owner :: b.companion.toList

def Binding.remaining (_ : Binding s row r) : List (Object s) :=
  (others s row.name).filter fun o => !candidate row.name (slot r) o.1

inductive Stop where
  | ownerCount | identity | family | companionCount | companionRecord | root
  deriving DecidableEq, Repr

/-- Operates on existing forest members. No supplied tree or root list. -/
def bind (s : Snapshot file limits) (row : SchemaRow)
    (r : Resolution s.free.image.header.schemaFormat row.name cols c)
    (src : CatalogEvidence s.free.image.header.schemaFormat row cols c) :
    Except Stop (Binding s row r) := do
  match ho : s.forest.objects.filter (fun o => named row.name o.1) with
  | [o] =>
    if hi : SchemaRow.ofRecord? o.1.record = some row then
      if hr : o.2.assembly.root = row.rootPage then
        if hf : o.2.assembly.family = family r.layout.tree then
          match hn : companionName? row.name r.layout,
              hc : (others s row.name).filter (fun a => candidate row.name (slot r) a.1) with
          | none, [] => return ⟨src, o, ho, hi, hr, hf, none, hc, hn.symm ▸ .absent⟩
          | some name, [idx] =>
            let [_, _, _, .integer raw, _] := idx.1.record | throw .companionRecord
            if hd : idx.1.record = [.text "index", .text name, .text row.name, .integer raw, .null] then
              if hp : (1 < raw.toInt ∧ idx.2.assembly.root = raw.toInt.toNat) ∧
                  idx.2.assembly.root ≠ row.rootPage then
                if hk : idx.2.assembly.family = .index then
                  return ⟨src, o, ho, hi, hr, hf, some idx, hc, hn.symm ▸ .present ⟨hd, hp.1, hk, hp.2⟩⟩
                else throw .family
              else throw .root
            else throw .companionRecord
          | _, _ => throw .companionCount
        else throw .family
      else throw .root
    else throw .identity
  | _ => throw .ownerCount

end Silmaril.Formats.Sqlite.Schema.PrimaryRoles
