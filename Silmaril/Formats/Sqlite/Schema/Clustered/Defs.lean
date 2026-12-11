module

public import Silmaril.Formats.Sqlite.Schema.LeafCatalog.Defs
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Defs
public import Silmaril.Formats.Sqlite.Integrity.WithoutRowid.PrimaryIndex.Defs
public import Silmaril.Formats.Sqlite.Integrity.Index.Defs

/-! A single canonical STRICT clustered table. This binding consumes a
physical snapshot. Record shape, key order and uniqueness are separate. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Schema.Clustered

open Silmaril.SQLite.Relational.Resolved (Table ColumnKey nameKey reserved)
open Integrity (Cell)
open Integrity.WithoutRowid
open BTree.Wire.Tree (Entry Limits)

structure Names where
  owner : String
  a : String
  v : String
  b : String
  deriving DecidableEq, Repr

def Names.column (n : Names) : Fin 3 → File.LeafCatalog.Column :=
  Vector.get #v[⟨n.a, .integer, false, false⟩, ⟨n.v, .int, false, false⟩, ⟨n.b, .int, false, false⟩]

def Names.Valid (n : Names) : Prop :=
  [n.owner, n.a, n.v, n.b].all File.LeafCatalog.identifier = true ∧
  reserved n.owner = false ∧
  ∀ i j, nameKey (n.column i).name = nameKey (n.column j).name → i = j

instance (n : Names) : Decidable n.Valid := by unfold Names.Valid; infer_instance

/-- The only accepted key shape. Rendering and slot selection use these
same terms. Complete SQL equality checks both referenced names in order. -/
def primary : ColumnKey 3 := ⟨⟨2, "binary", .asc⟩, [⟨0, "binary", .asc⟩]⟩

@[implicit_reducible] def Names.table (n : Names) : Table LeafCatalog.language where
  name := n.owner
  mode := .strict
  width := 3
  column i := ⟨(n.column i).name, .strict (n.column i).type, none, false⟩
  source _ := .supplied none
  layout := .withoutRowid primary

def Names.sql (n : Names) : String :=
  let cols := (List.finRange 3).map fun i => (n.column i).sql
  let pk := primary.positions.columns.map fun i => "\"" ++ (n.column i).name ++ "\""
  "CREATE TABLE \"" ++ n.owner ++ "\"(" ++ String.intercalate ", " cols ++
    ", PRIMARY KEY(" ++ String.intercalate ", " pk ++ ")) STRICT, WITHOUT ROWID"

def projection : PrimaryIndex.Projection :=
  let pk := primary.positions.columns.map Fin.val
  ⟨pk ++ (List.range 3).filter (!pk.contains ·), pk, List.range pk.length⟩

def Names.record (n : Names) (root : Int64) : List Value :=
  [.text "table", .text n.owner, .text n.owner, .integer root, .text n.sql]

variable {file : Bytes} {limits : Limits}

structure Binding (s : Integrity.WholeImage.Snapshot file limits) where
  names : Names
  valid : names.Valid
  root : Int64
  cell : Cell
  tree : Integrity.WholeImage.ReadTree s.free.image limits
  sole : s.forest.objects = [(cell, tree)]
  declaration : cell.record = names.record root
  rooted : 1 < root.toInt ∧ tree.assembly.root = root.toInt.toNat
  family : tree.assembly.family = .index

inductive Refusal where
  | catalog
  | declaration
  | root
  | family
  deriving Repr, DecidableEq

/-- Catalog text supplies candidate identifiers only. bind checks the entire
record against the declaration regenerated from those identifiers. -/
def bind (s : Integrity.WholeImage.Snapshot file limits) : Except Refusal (Binding s) :=
  match hc : s.forest.objects with
  | [(cell, tree)] => do
    let [_, _, _, .integer root, .text ddl] := cell.record | throw .declaration
    let _ :: t :: _ :: a :: _ :: v :: _ :: b :: _ := ddl.splitOn "\"" | throw .declaration
    let n : Names := ⟨t, a, v, b⟩
    if hd : n.Valid ∧ cell.record = n.record root then
      if hr : 1 < root.toInt ∧ tree.assembly.root = root.toInt.toNat then
        if hf : tree.assembly.family = .index then
          return ⟨n, hd.1, root, cell, tree, hc, hd.2, hr, hf⟩
        else throw .family
      else throw .root
    else throw .declaration
  | _ => .error .catalog

/-- Values in declared order. The non-key INT column is nullable. -/
structure Row where
  a : Int64
  v : Option Int64
  b : Int64
  deriving DecidableEq, Repr

def Row.tail (r : Row) : Value := (r.v.map Value.integer).getD .null

def Row.declared (r : Row) : List Value := [.integer r.a, r.tail, .integer r.b]

def Row.physical (r : Row) : List Value := [.integer r.b, .integer r.a, r.tail]

def Row.key (r : Row) : Integrity.Key := [r.b.toInt, r.a.toInt]

/-- Check width before the projection's zip. The slot labels and storage
classes must agree with the resolved column positions. -/
def restore? (xs : List Value) : Option Row :=
  if xs.length != 3 then none else
  match projection.declaredValues xs with
  | [(2, .integer b), (0, .integer a), (1, .integer v)] => some ⟨a, some v, b⟩
  | [(2, .integer b), (0, .integer a), (1, .null)] => some ⟨a, none, b⟩
  | _ => none

def row? (entry : Entry) : Option Row := do
  let .indexRecord raw := entry | none
  let values ← Record.decode? .utf8 (Bytes.ofList raw)
  restore? values.toList

variable {s : Integrity.WholeImage.Snapshot file limits}

/-- Retain traversal order, including all interior index records. -/
def Binding.rows? (b : Binding s) : Option (List Row) :=
  b.tree.assembly.entries.mapM row?

/-- Independent predicates for a future report consumer. Duplicates
can occur even on an unordered stream. Neither predicate gates binding. -/
def OrderedKeys (rows : List Row) : Prop := (rows.map Row.key).Pairwise (· ≤ ·)
def UniqueKeys (rows : List Row) : Prop := (rows.map Row.key).Nodup

instance (rows : List Row) : Decidable (OrderedKeys rows) := by unfold OrderedKeys; infer_instance
instance (rows : List Row) : Decidable (UniqueKeys rows) := by unfold UniqueKeys; infer_instance

end Silmaril.Formats.Sqlite.Schema.Clustered
