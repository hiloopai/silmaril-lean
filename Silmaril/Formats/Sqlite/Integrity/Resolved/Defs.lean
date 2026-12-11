module
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Report
public import Silmaril.Formats.Sqlite.Schema.LeafCatalog.Defs
public import Silmaril.Formats.Sqlite.Schema.IndexMetadata.Defs

/-! Bind resolved STRICT tables and explicit indexes to one whole-image
snapshot. Metadata is a checked witness, never a replacement catalog. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Resolved

open BTree.Wire.Tree (Limits)
open Silmaril.Formats.Sqlite.Schema
open File.LeafCatalog (Column)
open IndexMetadata (Observation)

def integerColumn (c : Column) : Bool := c.type == .int || c.type == .integer

def positions (cols : List Column) (f : Column → Bool) : List Nat :=
  cols.zipIdx.filterMap fun (c, i) => if f c then some i else none

def tableDef (t : LeafCatalog.Binding) : TableDef :=
  ⟨t.row.name, t.cols.length, t.alias?.map Fin.val, positions t.cols integerColumn,
    positions t.cols Column.notNull, []⟩

/-- WholeImage has already replaced the alias slot with the signed key.
NULL in another column remains available to the NOT NULL diagnostic.
Use the existing STRICT reader for all other representations. -/
def fits (cols : List Column) (row : Row) : Bool :=
  cols.length == row.values.length && (cols.zip row.values).all fun (c, v) =>
    if c.rowidAlias then v == .integer row.rowid
    else v == .null || (c.read? row.rowid v).isSome

variable {owner : LeafCatalog.Binding} {obs : Observation}

def indexDef (b : IndexMetadata.Binding owner.table obs) : IndexDef :=
  ⟨b.index.name owner.row.name, owner.row.name, b.key.columns.map (·.value.val),
    b.origin.uniqueness == .unique⟩

/-- Canonical spelling only. Identifiers come from the table binding and
the checked index name. There are no expression or SQL fragment inputs. -/
def indexSQL (b : IndexMetadata.Binding owner.table obs) : String :=
  let d := indexDef b
  let terms := b.key.columns.map fun k => "\"" ++ (owner.cols.get k.value).name ++ "\""
  "CREATE " ++ (if d.unique then "UNIQUE " else "") ++ "INDEX \"" ++ d.name ++
    "\" ON \"" ++ d.table ++ "\"(" ++ String.intercalate ", " terms ++ ")"

def Canonical (r : SchemaRow) (b : IndexMetadata.Binding owner.table obs) : Prop :=
  r.type = "index" ∧ r.name = (indexDef b).name ∧ r.tableName = owner.row.name ∧
    r.rootPage = b.root.toInt.toNat ∧ File.LeafCatalog.identifier r.name = true ∧
    b.origin = .created r.name b.origin.uniqueness r.sql ∧
    (∀ k ∈ b.key.columns, k.direction = .asc ∧ k.collation = "BINARY" ∧
      integerColumn (owner.cols.get k.value) = true) ∧ r.sql = indexSQL b

instance (r : SchemaRow) (b : IndexMetadata.Binding owner.table obs) : Decidable (Canonical r b) := by
  unfold Canonical; infer_instance

structure Index where
  row : SchemaRow
  owner : LeafCatalog.Binding
  observation : Observation
  binding : IndexMetadata.Binding owner.table observation
  canonical : Canonical row binding

inductive Entry where
  | table (binding : LeafCatalog.Binding)
  | index (binding : Index)

def Entry.object : Entry → Object
  | .table t => ⟨t.row, .table (tableDef t)⟩
  | .index i => ⟨i.row, .index (indexDef i.binding)⟩

def Entry.observation? : Entry → Option Observation
  | .table _ => none
  | .index i => some i.observation

def Entry.table? : Entry → Option LeafCatalog.Binding
  | .table t => some t
  | .index _ => none

def columns? (entries : List Entry) (d : TableDef) : Option (List Column) :=
  ((entries.filterMap Entry.table?).find? fun t => tableDef t == d).map (·.cols)

def schemaOf (entries : List Entry) : Report.Schema where
  interp sql := ((entries.find? fun e => e.object.row.sql == sql).map (·.object.definition))
  columnNames d := ((columns? entries d).getD []).map Column.name
  constraints d row := do
    let cols ← columns? entries d
    guard (fits cols row)
    return true

def ownerKey (t : LeafCatalog.Binding) : SchemaRow × TableDef × List Column :=
  (t.row, tableDef t, t.cols)

def Entry.Linked (entries : List Entry) : Entry → Prop
  | .table t => columns? entries (tableDef t) = some t.cols
  | .index i => ownerKey i.owner ∈ (entries.filterMap Entry.table?).map ownerKey

instance (entries : List Entry) (e : Entry) : Decidable (e.Linked entries) := by
  cases e <;> unfold Entry.Linked <;> infer_instance

/-- Compare every interpreted object, the actual tree root and family,
and the complete catalog fields of each index at the same position. -/
structure Slot where
  object : Option Object
  root : Nat
  family : LeafKind
  indexRecord : Option (List Value)
  deriving DecidableEq

variable {file : Bytes} {limits : Limits}

def actual {image : File.Image} (schema : Report.Schema)
    (p : Cell × WholeImage.ReadTree image limits) : Slot :=
  let a := p.2.assembly
  ⟨objectOf? schema.interp p.1, a.root, a.family, if a.family == .index then some p.1.record else none⟩

def Entry.expected (e : Entry) : Slot :=
  ⟨some e.object, e.object.row.rootPage, e.object.definition.kind, e.observation?.map (·.catalog)⟩

/-- Per-position interpretation of the actual decoded cell and assembly. -/
def Matches {image : File.Image} (schema : Report.Schema)
    (p : Cell × WholeImage.ReadTree image limits) (e : Entry) : Prop :=
  SchemaRow.ofRecord? p.1.record = some e.object.row ∧
    schema.interp e.object.row.sql = some e.object.definition ∧
    p.2.assembly.root = e.object.row.rootPage ∧
    p.2.assembly.family = e.object.definition.kind ∧
    ∀ o ∈ e.observation?, p.1.record = o.catalog

def indexRecords (s : WholeImage.Snapshot file limits) : List (List Value) :=
  s.forest.objects.filterMap fun p => if p.2.assembly.family == .index then some p.1.record else none

/-- The type fixes both the snapshot and the supplied observations. -/
structure Plan (s : WholeImage.Snapshot file limits) (observations : List Observation) where
  entries : List Entry
  names : (entries.map fun e => nameKey e.object.row.name).Nodup
  roots : (entries.map fun e => e.object.row.rootPage).Nodup
  sql : (entries.map fun e => e.object.row.sql).Nodup
  covers : s.forest.objects.map (actual (schemaOf entries)) = entries.map Entry.expected
  linked : ∀ e ∈ entries, e.Linked entries
  supplied : (entries.filterMap Entry.observation?).Perm observations

inductive Refusal where
  | declaration (root : Nat)
  | owner (name : String)
  | observation (name : String)
  | metadata (name : String)
  | syntax (name : String)
  | observations
  | catalog
  deriving DecidableEq, Repr

def bindIndex (tables : List LeafCatalog.Binding) (observations : List Observation)
    (cell : Cell) (r : SchemaRow) : Except Refusal Index := do
  let [owner] := tables.filter (·.row.name == r.tableName) | throw (.owner r.name)
  let [obs] := observations.filter (·.catalog == cell.record) | throw (.observation r.name)
  let some b := IndexMetadata.resolve? owner.table obs | throw (.metadata r.name)
  if h : Canonical r b then return ⟨r, owner, obs, b, h⟩ else throw (.syntax r.name)

/-- Reuse bind? per row, independent of packed leaf geometry. Preserve
the original catalog order even when an index precedes its owner. -/
def bind (s : WholeImage.Snapshot file limits) (observations : List Observation := []) :
    Except Refusal (Plan s observations) := do
  let rows ← s.forest.objects.mapM fun (cell, tree) => do
    let some r := SchemaRow.ofRecord? cell.record | throw (.declaration tree.assembly.root)
    return (cell, r)
  let tables ← (rows.filter (·.2.type == "table")).mapM fun (_, r) => do
    let some t := LeafCatalog.bind? r | throw (.declaration r.rootPage)
    return t.val
  let entries ← rows.mapM fun (cell, r) => do
    if r.type == "index" then return Entry.index (← bindIndex tables observations cell r)
    let some t := tables.find? (·.row == r) | throw (.declaration r.rootPage)
    return Entry.table t
  if ho : (entries.filterMap Entry.observation?).Perm observations then
    if h : (entries.map fun e => nameKey e.object.row.name).Nodup ∧
        (entries.map fun e => e.object.row.rootPage).Nodup ∧
        (entries.map fun e => e.object.row.sql).Nodup ∧
        s.forest.objects.map (actual (schemaOf entries)) = entries.map Entry.expected ∧
        ∀ e ∈ entries, e.Linked entries then
      return ⟨entries, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, ho⟩
    else throw .catalog
  else throw .observations

variable {s : WholeImage.Snapshot file limits} {observations : List Observation}

def Plan.schema (a : Plan s observations) : Report.Schema := schemaOf a.entries

/-- Inspect the same assemblies. A successful observation may contain errors. -/
def Plan.check (a : Plan s observations) (p : Profile) (b : Report.Budget) :
    Except WholeImage.Stop Report.View :=
  (WholeImage.inspect a.schema s).map fun c => Report.observe p b c.trace

inductive Stop where
  | checker (why : WholeImage.Stop)
  | binding (why : Refusal)
  deriving DecidableEq, Repr

def run (file : Bytes) (observations : List Observation) (p : Profile)
    (b : Report.Budget := .limited Report.defaultLimit) (limits : Limits := {}) : Except Stop Report.View :=
  match WholeImage.read file limits with
  | .error e => .error (.checker e)
  | .ok s => match bind s observations with
    | .error e => .error (.binding e)
    | .ok a => (a.check p b).mapError Stop.checker

end Silmaril.Formats.Sqlite.Integrity.Resolved
