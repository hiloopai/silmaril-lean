module
public import Silmaril.Formats.Sqlite.Integrity.Resolved.Defs

/-! An opt-in declaration binding. The original catalog cells and complete
assemblies stay in the snapshot. No report order or integrity verdict. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Resolved.Unique

open Silmaril.Formats.Sqlite.Schema
open Silmaril.SQLite.Relational.Resolved (ColumnKey ConstraintIndex Ordered)
open WholeImage (Snapshot ReadTree)

def NullableKey (t : LeafCatalog.Binding) (k : ColumnKey t.cols.length) : Prop :=
  (k.columns.map (·.value)).Nodup ∧ ∀ term ∈ k.columns,
    term.direction = .asc ∧ term.collation = "BINARY" ∧
    integerColumn (t.cols.get term.value) = true ∧
    (t.cols.get term.value).notNull = false ∧ (t.cols.get term.value).rowidAlias = false

instance (t : LeafCatalog.Binding) (k : ColumnKey t.cols.length) :
    Decidable (NullableKey t k) := by unfold NullableKey; infer_instance

/-- The column binding alone describes a constraint-free intermediate. -/
structure Declaration where
  base : LeafCatalog.Binding
  key : ColumnKey base.cols.length
  supported : NullableKey base key

def Declaration.constraintIndex (d : Declaration) : ConstraintIndex d.base.cols.length :=
  ⟨0, d.key⟩

@[implicit_reducible] def Declaration.table (d : Declaration) :
    Silmaril.SQLite.Relational.Resolved.Table LeafCatalog.language :=
  { d.base.table with uniqueKeys := [d.constraintIndex] }

def Declaration.expected (d : Declaration) : IndexDef :=
  ⟨d.constraintIndex.name d.base.row.name, d.base.row.name, d.key.columns.map (·.value.val), true⟩

/-- Regenerate the entire owner. Omitted ON CONFLICT is the only admitted policy. -/
def Declaration.row (d : Declaration) : SchemaRow :=
  let terms := d.key.columns.map fun k => "\"" ++ (d.base.cols.get k.value).name ++ "\""
  let fields := String.intercalate ", " (d.base.cols.map File.LeafCatalog.Column.sql)
  let sql := "CREATE TABLE \"" ++ d.base.row.name ++ "\"(" ++ fields ++
    ", UNIQUE(" ++ String.intercalate ", " terms ++ ")) STRICT"
  { d.base.row with sql }

def term? (t : LeafCatalog.Binding) (quoted : String) : Option (Ordered (Fin t.cols.length)) := do
  let i ← (List.finRange t.cols.length).find? fun i =>
    quoted == "\"" ++ (t.cols.get i).name ++ "\""
  return ⟨i, "BINARY", .asc⟩

/-- Splitting proposes candidates only. Neither a stripped table declaration
nor index metadata can authorize the original row. -/
def parse? (r : SchemaRow) : Option {d : Declaration // d.row = r} := do
  let [fields, suffix] := r.sql.splitOn ", UNIQUE(" | none
  let [terms, ""] := suffix.splitOn ")) STRICT" | none
  let t ← LeafCatalog.bind? {r with sql := fields ++ ") STRICT"}
  let first :: rest ← (terms.splitOn ", ").mapM (term? t.val) | none
  let key : ColumnKey t.val.cols.length := ⟨first, rest⟩
  if h : NullableKey t.val key then
    let d : Declaration := ⟨t.val, key, h⟩
    if exactRow : d.row = r then return ⟨d, exactRow⟩ else none
  else none

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits}
abbrev Slot (s : Snapshot file limits) := Cell × ReadTree s.free.image limits

/-- The root is read from the physical catalog, never inferred from a key. -/
def Declaration.record (d : Declaration) (root : Int64) : List Value :=
  [.text "index", .text d.expected.name, .text d.expected.table, .integer root, .null]

variable {s : Snapshot file limits}

/-- One optional explicit index checked against the same columns. -/
inductive Companion (d : Declaration) : Option (Slot s) → Option IndexMetadata.Observation → Type
  | absent : Companion d none none
  | present {x : Slot s} {obs : IndexMetadata.Observation}
      (r : SchemaRow) (b : IndexMetadata.Binding d.base.table obs)
      (decoded : SchemaRow.ofRecord? x.1.record = some r) (original : obs.catalog = x.1.record)
      (canonical : Canonical r b) (key : NullableKey d.base b.key)
      (distinct : ¬ SameName r.name d.row.name ∧ ¬ SameName r.name d.expected.name)
      (tree : x.2.assembly.family = .index ∧ x.2.assembly.root = r.rootPage) :
      Companion d (some x) (some obs)

def companion? (d : Declaration) (x : Option (Slot s)) (obs : Option IndexMetadata.Observation) :
    Option (Companion d x obs) :=
  match x, obs with
  | none, none => some .absent
  | some obj, some o =>
    match hr : SchemaRow.ofRecord? obj.1.record with
    | none => none
    | some r => do
      let b ← IndexMetadata.resolve? d.base.table o
      if h : o.catalog = obj.1.record ∧ Canonical r b ∧ NullableKey d.base b.key ∧
          (¬ SameName r.name d.row.name ∧ ¬ SameName r.name d.expected.name) ∧
          obj.2.assembly.family = .index ∧ obj.2.assembly.root = r.rootPage then
        return .present r b hr h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      else none
  | _, _ => none

/-- Catalog order only. Either binding row may follow the owner first. -/
structure Slots (s : Snapshot file limits) where
  owner : Slot s
  auto : Slot s
  extra : Option (Slot s)
  covers : s.forest.objects = owner :: auto :: extra.toList ∨
    s.forest.objects = owner :: (extra.toList ++ [auto])

def slots? (s : Snapshot file limits) : Option (Slots s) :=
  match h : s.forest.objects with
  | [t, a] => some ⟨t, a, none, .inl h⟩
  | [t, x, y] =>
    if x.1.record[4]? == some .null then some ⟨t, x, some y, .inl h⟩
    else some ⟨t, y, some x, .inr h⟩
  | _ => none

structure Binding (s : Snapshot file limits) (obs : Option IndexMetadata.Observation) where
  slots : Slots s
  decl : Declaration
  decoded : SchemaRow.ofRecord? slots.owner.1.record = some decl.row
  parsed : (parse? decl.row).map Subtype.val = some decl
  ownerTree : slots.owner.2.assembly.family = .table ∧ slots.owner.2.assembly.root = decl.row.rootPage
  root : Int64
  original : slots.auto.1.record = decl.record root
  autoTree : 1 < root.toInt ∧ slots.auto.2.assembly.family = .index ∧
    slots.auto.2.assembly.root = root.toInt.toNat
  distinct : (s.forest.objects.map (·.2.assembly.root)).Nodup
  extra : Companion decl slots.extra obs

/-- A reusable pair without a traversal-order decision. -/
def Binding.automatic {obs : Option IndexMetadata.Observation} (b : Binding s obs) :
    IndexDef × BTree.Wire.Tree.Assembly :=
  (b.decl.expected, b.slots.auto.2.assembly)

def Companion.explicit? {d : Declaration} {x : Option (Slot s)} {obs : Option IndexMetadata.Observation} :
    Companion d x obs → Option (IndexDef × BTree.Wire.Tree.Assembly)
  | .absent => none
  | .present (x := obj) _ b _ _ _ _ _ _ => some (indexDef b, obj.2.assembly)

/-- Derived metadata. No observation is consumed for the constraint. -/
def Binding.observation {obs : Option IndexMetadata.Observation} (b : Binding s obs) :
    IndexMetadata.Observation :=
  IndexMetadata.describe b.decl.table (.automaticUnique 0) b.root b.decl.key

inductive Refusal where
  | catalog
  | declaration
  | automatic
  | companion
  deriving DecidableEq, Repr

/-- The sole optional observation is for the explicit index. Binding does
not inspect entries, count them or require that they match the table. -/
def bind (s : Snapshot file limits) (obs : Option IndexMetadata.Observation := none) :
    Except Refusal (Binding s obs) := do
  let some slots := slots? s | throw .catalog
  match hr : SchemaRow.ofRecord? slots.owner.1.record with
  | none => throw .declaration
  | some r =>
    match hp : parse? r with
    | none => throw .declaration
    | some d =>
      let some (.integer root) := (slots.auto.1.record[3]? : Option Value) | throw .automatic
      if h : (slots.owner.2.assembly.family = .table ∧ slots.owner.2.assembly.root = d.val.row.rootPage) ∧
          slots.auto.1.record = d.val.record root ∧
          (1 < root.toInt ∧ slots.auto.2.assembly.family = .index ∧
            slots.auto.2.assembly.root = root.toInt.toNat) ∧
          (s.forest.objects.map (·.2.assembly.root)).Nodup then
        let some e := companion? d.val slots.extra obs | throw .companion
        have decoded : SchemaRow.ofRecord? slots.owner.1.record = some d.val.row := by rw [d.property, hr]
        have parsed : (parse? d.val.row).map Subtype.val = some d.val := by rw [d.property, hp]; rfl
        return ⟨slots, d.val, decoded, parsed, h.1, root, h.2.1, h.2.2.1, h.2.2.2, e⟩
      else throw .automatic

end Silmaril.Formats.Sqlite.Integrity.Resolved.Unique
