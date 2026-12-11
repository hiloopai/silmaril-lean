module
public import Silmaril.Formats.Sqlite.Integrity.Clustered.Diagnostic.Defs
public import Silmaril.Formats.Sqlite.Integrity.Resolved.Defs

/-! Logical diagnostics over owners in a checked forest. The supplied
declarations and schedule are witnesses, not a new schema resolver. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.OwnerReport
open BTree.Wire.Tree (Assembly Limits)
open WholeImage (Snapshot)
open Report (Issue View Budget)
open Clustered

variable {file : Bytes} {limits : Limits}

/-- Only the declaration and location participate in role selection.
Neither a tree nor a physical verdict can be recovered from this view. -/
structure Site where
  cell : Cell
  root : Nat
  family : LeafKind
  deriving DecidableEq

structure Catalog where
  size : Nat
  get : Fin size → Site
  deriving DecidableEq

def catalogOf (s : Snapshot file limits) : Catalog :=
  ⟨s.forest.objects.length, fun i =>
    let p := s.forest.objects.get i
    ⟨p.1, p.2.assembly.root, p.2.assembly.family⟩⟩

instance : CoeOut (Snapshot file limits) Catalog := ⟨catalogOf⟩

abbrev Slot (s : Catalog) := Fin s.size

def cell (s : Snapshot file limits) (i : Slot s) := (s.forest.objects.get i).1
def tree (s : Snapshot file limits) (i : Slot s) := (s.forest.objects.get i).2.assembly

section Roles

/-- A secondary is attached to a rowid owner only. -/
structure Secondary (s : Catalog) where
  pos : Slot s
  decl : Resolved.Index

inductive Storage (s : Catalog) where
  | rowid (decl : Schema.LeafCatalog.Binding) (indexes : List (Secondary s))
  | primary (names : Schema.Clustered.Names)

structure Owner (s : Catalog) where
  pos : Slot s
  storage : Storage s

variable {s : Catalog}

def Secondary.Matches (i : Secondary s) (d : Schema.LeafCatalog.Binding) : Prop :=
  Resolved.ownerKey i.decl.owner = Resolved.ownerKey d ∧
  SchemaRow.ofRecord? (s.get i.pos).cell.record = some i.decl.row ∧
  (s.get i.pos).cell.record = i.decl.observation.catalog ∧
  (s.get i.pos).root = i.decl.row.rootPage ∧ (s.get i.pos).family = .index

instance (i : Secondary s) (d : Schema.LeafCatalog.Binding) : Decidable (i.Matches d) := by
  unfold Secondary.Matches
  infer_instance

def Owner.indexes (o : Owner s) : List (Secondary s) :=
  match o.storage with | .rowid _ xs => xs | .primary _ => []

def Owner.name (o : Owner s) : String :=
  match o.storage with | .rowid d _ => d.row.name | .primary n => n.owner

def Owner.slots (o : Owner s) : List (Slot s) := o.pos :: o.indexes.map Secondary.pos

def Owner.names (o : Owner s) : List String := o.name :: o.indexes.map (·.decl.row.name)

/-- Validate the exact original catalog object and physical family. A
clustered primary root is a table and contributes exactly one slot. -/
def Owner.Matches (o : Owner s) : Prop :=
  let a := s.get o.pos
  let c := a.cell
  match o.storage with
  | .rowid d xs =>
    SchemaRow.ofRecord? c.record = some d.row ∧ a.root = d.row.rootPage ∧
    a.family = .table ∧ ∀ i ∈ xs, i.Matches d
  | .primary n =>
    n.Valid ∧ c.record = n.record (Int64.ofNat a.root) ∧
    (Int64.ofNat a.root).toInt = a.root ∧ 1 < a.root ∧ a.family = .index

instance (o : Owner s) : Decidable o.Matches := by
  unfold Owner.Matches
  cases o.storage <;> infer_instance

/-- Coverage does not choose traversal order. Page 1 is implicit. -/
def Covers (s : Catalog) (os : List (Owner s)) : Prop :=
  let slots := os.flatMap Owner.slots
  let names := os.flatMap Owner.names
  slots.Perm (List.finRange s.size) ∧
  (1 :: slots.map (fun i => (s.get i).root)).Nodup ∧
  (names.map nameKey).Nodup ∧ names.all WholeImage.TableOrder.ordinary = true

instance (os : List (Owner s)) : Decidable (Covers s os) := by unfold Covers; infer_instance

/-- Fresh, pre-resize table hash. Each explicit index was loaded after
its owner and prepended. Positions are catalog ordinals, never root numbers. -/
def ScanOrder (os : List (Owner s)) : Prop :=
  os.length ≤ 3 ∧ os.Pairwise (fun x y => y.pos < x.pos) ∧
    ∀ o ∈ os, (∀ i ∈ o.indexes, o.pos < i.pos) ∧
      o.indexes.Pairwise (fun x y => y.pos < x.pos)

instance (os : List (Owner s)) : Decidable (ScanOrder os) := by unfold ScanOrder; infer_instance

structure Selection (s : Catalog) where
  owners : List (Owner s)
  coherent : ∀ o ∈ owners, o.Matches
  covers : Covers s owners
  order : ScanOrder owners

end Roles

variable {s : Snapshot file limits}

def Secondary.pair (i : Secondary s) : WholeImage.IndexOrder.Pair :=
  (Resolved.indexDef i.decl.binding, tree s i.pos)

structure Plan (s : Snapshot file limits) where
  owners : List (Owner s)
  coherent : ∀ o ∈ owners, o.Matches
  covers : Covers s owners
  order : ScanOrder owners

inductive Stop where
  | physical (why : WholeImage.Stop)
  | declaration
  | coverage
  | schedule
  | producer (why : WholeImage.Stop)
  | projection
  deriving DecidableEq, Repr

def Plan.selection (a : Plan s) : Selection (catalogOf s) :=
  ⟨a.owners, a.coherent, a.covers, a.order⟩

instance : CoeOut (Plan s) (Selection (catalogOf s)) := ⟨Plan.selection⟩

def select (s : Catalog) (os : List (Owner s)) : Except Stop (Selection s) :=
  if h : ∀ o ∈ os, o.Matches then
    if hc : Covers s os then
      if ho : ScanOrder os then .ok ⟨os, h, hc, ho⟩ else .error .schedule
    else .error .coverage
  else .error .declaration

def certify (s : Snapshot file limits) (os : List (Owner s)) : Except Stop (Plan s) :=
  (select s os).map fun a => ⟨a.owners, a.coherent, a.covers, a.order⟩

/-- Uncapped, tagged logical atoms. No SQL rendering or physical batch. -/
structure Groups where
  counts : List Issue
  rows : List Issue
  deriving DecidableEq, Repr

def isCount : Issue → Bool
  | .count _ => true
  | _ => false

def Groups.Tagged (g : Groups) : Prop :=
  (∀ i ∈ g.counts, isCount i = true) ∧
  (∀ i ∈ g.rows, isCount i = false ∧ i.btree = false)

def trace (gs : List Groups) : List Issue :=
  gs.flatMap Groups.counts ++ gs.flatMap Groups.rows

/-- Reuse the two producers and the independent single-table verdict audit. -/
def rowidGroups (schema : Report.Schema) (t : Report.TableData) : Except Stop Groups :=
  match Report.rowIssues schema t with
  | .error why => .error (.producer (.unsupported (reprStr why)))
  | .ok rows =>
    let g := Groups.mk (Report.countIssues t) rows
    let xs := g.counts ++ g.rows
    if (Report.project .quick xs = [] ↔ WholeImage.Quick schema [t]) ∧
        (xs = [] ↔ WholeImage.Full schema [t]) then .ok g
    else .error (.producer .disagreement)

def primaryGroups (n : Schema.Clustered.Names) (a : Assembly) : Except Stop Groups :=
  match a.entries.mapM Diagnostic.record? with
  | none => .error .projection
  | some ts => .ok ⟨[], Diagnostic.trace n ts⟩

/-- Low-level producer. Only a Plan establishes declaration fidelity,
coverage and traversal order. -/
def produce (o : Owner s) : Except Stop Groups :=
  match o.storage with
  | .primary n => primaryGroups n (tree s o.pos)
  | .rowid d indexes =>
    match WholeImage.projectTable (indexes.map Secondary.pair) (Resolved.tableDef d, tree s o.pos) with
    | .error why => .error (.producer why)
    | .ok t => rowidGroups (Resolved.schemaOf [.table d]) t

def inspect (plan : Plan s) : Except Stop (List Groups) := plan.owners.mapM produce

def check (plan : Plan s) (p : Profile) (m : Budget := .limited Report.defaultLimit) : Except Stop View :=
  (inspect plan).map (fun gs => Report.observe p m (trace gs))

/-- A downstream caller supplies witnesses on the returned snapshot.
A physical failure cannot invoke that caller or yield a partial view. -/
def run (file : Bytes) (limits : Limits) (supply : (s : Snapshot file limits) → Except Stop (Plan s))
    (p : Profile) (m : Budget := .limited Report.defaultLimit) : Except Stop View :=
  match WholeImage.read file limits with
  | .error why => .error (.physical why)
  | .ok s => (supply s).bind (fun plan => check plan p m)

end Silmaril.Formats.Sqlite.Integrity.OwnerReport
