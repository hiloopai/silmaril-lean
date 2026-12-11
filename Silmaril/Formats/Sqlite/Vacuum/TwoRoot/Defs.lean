module

public import Silmaril.Formats.Sqlite.Vacuum.Clustered.Defs
public import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Order.Defs

/-! A bounded conjunction for one clustered table and one secondary.
No SQL execution, combined PRAGMA report or publication authority. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.TwoRoot

open BTree.Wire.Tree (Limits)
open Integrity.WholeImage (Snapshot)
open Schema.ClusteredSecondary (Binding TreeAt)
variable {file : Bytes} {limits : Limits} {s : Snapshot file limits}

inductive Side where
  | source
  | target

def Side.primary : Side → Nat | .source => 2 | .target => 3
def Side.mode : Side → WholePlan.Mode | .source => .off | .target => .incremental

def Profile (side : Side) (b : Binding s) : Prop :=
  let h := s.free.image.header
  h.pageSize = 1024 ∧ h.reserved = 0 ∧ WholePlan.modeOf h = side.mode ∧
  b.owner.names = ⟨"t", "a", "v", "b"⟩ ∧ b.spec.name = "ix" ∧ b.spec.shape = .va ∧
  b.owner.primary.tree.assembly.root = side.primary ∧ b.secondary.tree.assembly.root = side.primary + 1

instance (side : Side) (b : Binding s) : Decidable (Profile side b) := by unfold Profile; infer_instance

def primaryRow (b : Binding s) (raw : Bytes) : SchemaRow :=
  let n := b.owner.names
  ⟨1, "table", n.owner, n.owner, b.owner.primary.tree.assembly.root, some n.sql, raw⟩

def secondaryRow (b : Binding s) (raw : Bytes) : SchemaRow :=
  ⟨2, "index", b.spec.name, b.owner.names.owner, b.secondary.tree.assembly.root,
    some (b.spec.sql b.owner.names), raw⟩

/-- Align raw page-1 payloads and signed keys with both complete declarations. -/
def Catalog (b : Binding s) (p q : Bytes) : Prop :=
  let enc := s.free.image.header.encoding
  WholePlan.contents s.forest.schema.assembly = .table [(1, p), (2, q)] ∧
  b.owner.primary.cell.rowid = some 1 ∧ b.secondary.cell.rowid = some 2 ∧
  schemaRow? enc (1, p) = some (primaryRow b p) ∧ schemaRow? enc (2, q) = some (secondaryRow b q)

instance (b : Binding s) (p q : Bytes) : Decidable (Catalog b p q) := by unfold Catalog; infer_instance

structure Certificate (file : Bytes) (limits : Limits) (side : Side) where
  snapshot : Snapshot file limits
  read : Integrity.WholeImage.read file limits = .ok snapshot
  binding : Binding snapshot
  bound : Schema.ClusteredSecondary.bind snapshot = .ok binding
  profile : Profile side binding
  header : Bytes
  headerRead : firstPageHeader snapshot.free.image = .ok header
  p : Bytes
  q : Bytes
  catalog : Catalog binding p q
  primarySlots : Clustered.HeightRule.validated.accepts binding.owner.primary.tree.assembly.tree
  secondarySlots : Clustered.HeightRule.validated.accepts binding.secondary.tree.assembly.tree
  rows : List Schema.Clustered.Row
  projected : binding.owner.rows? = some rows
  primary : Integrity.Clustered.trace binding.owner.names.owner rows = []
  ordered : binding.ordered? = some true
  corresponds : binding.corresponds? = some true

def object (row : SchemaRow) (t : TreeAt s) : Object :=
  let a := t.tree.assembly
  ⟨row, some ⟨WholePlan.contents a, a.treeClaim, a.overflowClaims⟩⟩

def Certificate.db {side : Side} (v : Certificate file limits side) : Supported :=
  let b := v.binding
  ⟨v.snapshot.free.image, v.header,
   [object (primaryRow b v.p) b.owner.primary, object (secondaryRow b v.q) b.secondary]⟩

inductive Stop where
  | physical (why : Integrity.WholeImage.Stop)
  | declaration (why : Schema.Clustered.Refusal)
  | header (why : Error)
  | profile
  | catalog
  | slots (root : Nat)
  | primaryProjection
  | primaryIssues (issues : List Integrity.Report.Issue)
  | secondaryProjection
  | secondaryOrder
  | correspondenceProjection
  | correspondence
  | into
  | preservation
  | transition
  deriving Repr

def demand (p : Prop) [Decidable p] (why : Stop) : Except Stop (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

def verdict (flag : Option Bool) (missing failed : Stop) :
    Except Stop (PLift (flag = some true)) :=
  demand (flag = some true) (if flag.isNone then missing else failed)

/-- No repair or sorting. Each producer observes this same bound snapshot. -/
def certify (file : Bytes) (limits : Limits) (side : Side) :
    Except Stop (Certificate file limits side) := do
  match hr : Integrity.WholeImage.read file limits with
  | .error e => throw (.physical e)
  | .ok snap => match hb : Schema.ClusteredSecondary.bind snap with
    | .error e => throw (.declaration e)
    | .ok b =>
      let ⟨hf⟩ ← demand (Profile side b) .profile
      match hh : firstPageHeader snap.free.image with
      | .error e => throw (.header e)
      | .ok hdr =>
        let .table [(_, p), (_, q)] := WholePlan.contents snap.forest.schema.assembly | throw .catalog
        let ⟨hc⟩ ← demand (Catalog b p q) .catalog
        let a := b.owner.primary.tree.assembly
        let j := b.secondary.tree.assembly
        let ⟨ha⟩ ← demand (Clustered.HeightRule.validated.accepts a.tree) (.slots a.root)
        let ⟨hj⟩ ← demand (Clustered.HeightRule.validated.accepts j.tree) (.slots j.root)
        match hp : b.owner.rows? with
        | none => throw .primaryProjection
        | some rows =>
          let issues := Integrity.Clustered.trace b.owner.names.owner rows
          let ⟨ht⟩ ← demand (issues = []) (.primaryIssues issues)
          let ⟨ho⟩ ← verdict b.ordered? .secondaryProjection .secondaryOrder
          let ⟨hm⟩ ← verdict b.corresponds? .correspondenceProjection .correspondence
          return ⟨snap, hr, b, hb, hf, hdr, hh, p, q, hc, ha, hj, rows, hp, ht, ho, hm⟩

structure Replay (before : Certificate file limits .source) (output : Bytes) (into? : Option String) where
  inPlace : into? = none
  after : Certificate output limits .target
  geometry : Options.geometry {} before.db.image.header = .ok (1024, 0)
  transition : InPlace.Transition before.db after.db
  primary : after.binding.owner.primary.tree.assembly.entries = before.binding.owner.primary.tree.assembly.entries
  secondary : after.binding.secondary.tree.assembly.entries = before.binding.secondary.tree.assembly.entries
  declared : after.rows = before.rows

/-- Fixed in-place NONE → INCREMENTAL. Source is the immutable post-PRAGMA image. -/
def replay (before : Certificate file limits .source) (output : Bytes) (into? : Option String) :
    Except Stop (Replay before output into?) := do
  let ⟨hi⟩ ← demand (into? = none) .into
  match hg : Options.geometry {} before.db.image.header with
  | .error e => throw (.header e)
  | .ok size =>
    let ⟨hs⟩ ← demand (size = (1024, 0)) .profile
    let after ← certify output limits .target
    let ⟨h⟩ ← demand (after.binding.owner.primary.tree.assembly.entries = before.binding.owner.primary.tree.assembly.entries ∧
      after.binding.secondary.tree.assembly.entries = before.binding.secondary.tree.assembly.entries ∧
      after.rows = before.rows) .preservation
    let ⟨ht⟩ ← demand (InPlace.Transition before.db after.db) .transition
    return ⟨hi, after, hs ▸ hg, ht, h.1, h.2.1, h.2.2⟩

end Silmaril.Formats.Sqlite.Vacuum.TwoRoot
