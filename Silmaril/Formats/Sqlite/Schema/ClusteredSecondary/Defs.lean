module

public import Silmaril.Formats.Sqlite.Schema.Clustered.Defs
public import Silmaril.Formats.Sqlite.Schema.IndexMetadata.Defs
public import Silmaril.Semantics.SQLite.Relational.Schema.SecondaryLocator.Defs

/-! Opt-in physical binding for a clustered owner and one explicit index.
Only catalog records and roots are checked here. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Schema.ClusteredSecondary

open Silmaril.SQLite.Relational.Resolved
open Integrity.WholeImage (Snapshot ReadTree)
open Clustered (Names Refusal)
variable {file : Bytes} {limits : BTree.Wire.Tree.Limits}

/-- A catalog object and its independent index-family assembly. -/
structure TreeAt (s : Snapshot file limits) where
  cell : Integrity.Cell
  tree : ReadTree s.free.image limits
  root : Int64
  present : (cell, tree) ∈ s.forest.objects
  rooted : 1 < root.toInt ∧ tree.assembly.root = root.toInt.toNat
  family : tree.assembly.family = .index

/-- Common declaration and primary root evidence, independent of catalog size. -/
structure Owner (s : Snapshot file limits) where
  names : Names
  valid : names.Valid
  primary : TreeAt s
  declaration : primary.cell.record = names.record primary.root

variable {s : Snapshot file limits}

def Owner.ofSingleton (b : Clustered.Binding s) : Owner s :=
  ⟨b.names, b.valid, ⟨b.cell, b.tree, b.root, by simp [b.sole], b.rooted, b.family⟩, b.declaration⟩

def Owner.rows? (o : Owner s) : Option (List Clustered.Row) :=
  o.primary.tree.assembly.entries.mapM Clustered.row?

/-- Positions refer to the owner's roles, independently of identifier spelling. -/
inductive Shape where
  | ab | va
  deriving DecidableEq, Repr

def Shape.key : Shape → ColumnKey 3
  | .ab => ⟨⟨0, "binary", .asc⟩, [⟨2, "binary", .asc⟩]⟩
  | .va => ⟨⟨1, "binary", .asc⟩, [⟨0, "binary", .asc⟩]⟩

structure Secondary where
  name : String
  shape : Shape

def Secondary.Valid (x : Secondary) (n : Names) : Prop :=
  File.LeafCatalog.identifier x.name = true ∧ reserved x.name = false ∧
    nameKey x.name ≠ nameKey n.owner

instance (x : Secondary) (n : Names) : Decidable (x.Valid n) := by
  unfold Secondary.Valid; infer_instance

def Secondary.sql (x : Secondary) (n : Names) : String :=
  let cols := x.shape.key.positions.columns.map fun i => "\"" ++ (n.column i).name ++ "\""
  "CREATE INDEX \"" ++ x.name ++ "\" ON \"" ++ n.owner ++ "\"(" ++ String.intercalate ", " cols ++ ")"

def Secondary.record (x : Secondary) (n : Names) (root : Int64) : List Value :=
  [.text "index", .text x.name, .text n.owner, .integer root, .text (x.sql n)]

def Secondary.index (x : Secondary) : CreatedIndex LeafCatalog.language 3 :=
  let k := x.shape.key
  ⟨x.name, .nonunique, ⟨IndexMetadata.columnTerm k.first, k.rest.map IndexMetadata.columnTerm⟩, none⟩

@[implicit_reducible] def Secondary.table (x : Secondary) (n : Names) : Table LeafCatalog.language :=
  { n.table with created := [x.index] }

def Secondary.plan (x : Secondary) (n : Names) : SecondaryLocator.Plan (x.table n) (0 : Fin 1) where
  primary := Clustered.primary
  key := x.shape.key
  clustered := rfl
  full := rfl
  columns := by rcases x with ⟨_, _ | _⟩ <;> rfl
  distinct := by
    change (Clustered.primary.columns.map SecondaryLocator.identity).Nodup
    decide +kernel

structure Binding (s : Snapshot file limits) where
  owner : Owner s
  spec : Secondary
  valid : spec.Valid owner.names
  secondary : TreeAt s
  declaration : secondary.cell.record = spec.record owner.names secondary.root
  separate : owner.primary.tree.assembly.root ≠ secondary.tree.assembly.root
  objects : s.forest.objects =
    [(owner.primary.cell, owner.primary.tree), (secondary.cell, secondary.tree)]

def Binding.plan (b : Binding s) := b.spec.plan b.owner.names

/-- Quoted fragments and the index name are candidates only. Require both
complete catalog records. Neither tree's data entries gate this step. -/
def bind (s : Snapshot file limits) : Except Refusal (Binding s) :=
  match hc : s.forest.objects with
  | [(c, t), (d, u)] => do
    let [_, _, _, .integer r, .text ddl] := c.record | throw .declaration
    let _ :: owner :: _ :: a :: _ :: v :: _ :: b :: _ := ddl.splitOn "\"" | throw .declaration
    let n : Names := ⟨owner, a, v, b⟩
    let [_, .text name, _, .integer q, .text ix] := d.record | throw .declaration
    let x : Secondary := ⟨name, if ix = (Secondary.mk name .ab).sql n then .ab else .va⟩
    if hd : n.Valid ∧ c.record = n.record r ∧ x.Valid n ∧ d.record = x.record n q then
      if hr : (1 < r.toInt ∧ t.assembly.root = r.toInt.toNat) ∧
          (1 < q.toInt ∧ u.assembly.root = q.toInt.toNat) ∧ t.assembly.root ≠ u.assembly.root then
        if hf : t.assembly.family = .index ∧ u.assembly.family = .index then
          let p : TreeAt s := ⟨c, t, r, by simp [hc], hr.1, hf.1⟩
          let i : TreeAt s := ⟨d, u, q, by simp [hc], hr.2.1, hf.2⟩
          return ⟨⟨n, hd.1, p, hd.2.1⟩, x, hd.2.2.1, i, hd.2.2.2, hr.2.2, hc⟩
        else throw .family
      else throw .root
    else throw .declaration
  | _ => .error .catalog

/-- Expected values of the complete secondary record for a given owner row. -/
def Binding.project (b : Binding s) (r : Clustered.Row) : List Value :=
  b.plan.fields.map fun k => r.declared.get k.value

end Silmaril.Formats.Sqlite.Schema.ClusteredSecondary
