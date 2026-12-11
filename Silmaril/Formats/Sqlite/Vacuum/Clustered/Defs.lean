module

public import Silmaril.Formats.Sqlite.Integrity.Clustered.Defs
public import Silmaril.Formats.Sqlite.Vacuum.WholePlan.Maps

/-! Pure replay for a single independently bound WITHOUT ROWID table.
No generator, publication authority or change to the rowid resolver. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.Clustered

open BTree.Wire.Tree (Limits)
open Integrity.WholeImage (Snapshot)
open Schema.Clustered (Binding Row)
variable {source output : Bytes} {limits : Limits} {s : Snapshot source limits}

/-- Match the raw page-1 record to the complete declaration and local
root already checked by the clustered binder. -/
def catalogRow (b : Binding s) (raw : Int64 × Bytes) : SchemaRow :=
  ⟨raw.1, "table", b.names.owner, b.names.owner, b.tree.assembly.root, some b.names.sql, raw.2⟩

structure Verified (file : Bytes) (limits : Limits) where
  snapshot : Snapshot file limits
  read : Integrity.WholeImage.read file limits = .ok snapshot
  binding : Binding snapshot
  bound : Schema.Clustered.bind snapshot = .ok binding
  rows : List Row
  projected : binding.rows? = some rows
  report : Integrity.Report.observe .full .unlimited
    (Integrity.Clustered.trace binding.names.owner rows) = ⟨[], 0⟩
  headerPrefix : Bytes
  headerRead : firstPageHeader snapshot.free.image = .ok headerPrefix
  raw : Int64 × Bytes
  catalog : WholePlan.contents snapshot.forest.schema.assembly = .table [raw]
  key : binding.cell.rowid = some raw.1
  decoded : schemaRow? snapshot.free.image.header.encoding raw = some (catalogRow binding raw)

/-- Use the original header, catalog payload, primary records and
ownership claims. A logical table has index-family contents here. -/
def Verified.db (v : Verified source limits) : Supported :=
  let a := v.binding.tree.assembly
  let tree := Tree.mk (WholePlan.contents a) a.treeClaim a.overflowClaims
  ⟨v.snapshot.free.image, v.headerPrefix, [⟨catalogRow v.binding v.raw, some tree⟩]⟩

inductive Failure where
  | stopped (why : Integrity.Clustered.Stop)
  | issues (view : Integrity.Report.View)
  | header (why : Error)
  | catalog
  | into
  | profile
  | transition
  deriving Repr

/-- Inspect the original projected rows once. check_projected identifies
the resulting view with the shared unlimited full check on this binding. -/
def verify (file : Bytes) (limits : Limits) : Except Failure (Verified file limits) :=
  match hr : Integrity.WholeImage.read file limits with
  | .error e => .error (.stopped (.physical e))
  | .ok snap => match hb : Schema.Clustered.bind snap with
    | .error e => .error (.stopped (.declaration e))
    | .ok b => match hp : b.rows? with
      | none => .error (.stopped .projection)
      | some rows =>
        let view := Integrity.Report.observe .full .unlimited (Integrity.Clustered.trace b.names.owner rows)
        if hf : view = ⟨[], 0⟩ then
          match hh : firstPageHeader snap.free.image with
          | .error e => .error (.header e)
          | .ok hdr => match hc : WholePlan.contents snap.forest.schema.assembly with
            | .table [raw] =>
              if h : b.cell.rowid = some raw.1 ∧
                  schemaRow? snap.free.image.header.encoding raw = some (catalogRow b raw) then
                .ok ⟨snap, hr, b, hb, rows, hp, hf, hdr, hh, raw, hc, h.1, h.2⟩
              else .error .catalog
            | _ => .error .catalog
        else .error (.issues view)

/-- Both paths require the shared bounded, uniform leaf-depth check. -/
inductive HeightRule where
  | three
  | validated

/-- Match the assembled slot counts to the page headers used by layoutOk.
This makes its record-count argument available across the partial reader. -/
def HeightRule.accepts (rule : HeightRule) (t : BTree.Wire.Tree.PhysicalTree) : Prop :=
  match rule with
  | .three => Integrity.WholeImage.height? Integrity.Tree.maxLevels t = some 3
  | .validated => ∀ p ∈ t.pagesEvidence, p.cells.length = p.header.cellCount

instance (rule : HeightRule) (t : BTree.Wire.Tree.PhysicalTree) :
    Decidable (rule.accepts t) := by cases rule <;> unfold HeightRule.accepts <;> infer_instance

/-- Only the complete traversal rule can opt into the source page size.
There is no caller-supplied output size. -/
inductive PageSizeRule : HeightRule → Type where
  | fixed512 (rule : HeightRule) : PageSizeRule rule
  | source : PageSizeRule .validated

def PageSizeRule.size {rule : HeightRule} (pages : PageSizeRule rule) (h : File.Header) : Nat :=
  match pages with
  | .fixed512 _ => 512
  | .source => h.pageSize

/-- New catalog rules require complete traversal evidence. Only twoToOne
changes the observation, and only for a sole catalog key of 2. -/
inductive CatalogRule : HeightRule → Type where
  | fixed {rule : HeightRule} : CatalogRule rule
  | keep : CatalogRule .validated
  | twoToOne : CatalogRule .validated

def CatalogRule.root {rule} (catalog : CatalogRule rule) (v : Verified source limits) : Nat :=
  match catalog with
  | .fixed => 2
  | .keep | .twoToOne => v.binding.root.toInt.toNat

def CatalogRule.key {rule} : CatalogRule rule → Int64
  | .fixed | .keep => 1
  | .twoToOne => 2

/-- A writer input and comparison view only. The verified source, header,
raw schema payload, root, primary records and claims remain untouched. -/
def CatalogRule.plan {rule} (catalog : CatalogRule rule) (v : Verified source limits) : Supported :=
  let db := v.db
  { db with objects := match catalog with
    | .fixed | .keep => db.objects
    | .twoToOne => db.objects.map fun o => { o with schema := { o.schema with rowid := 1 } } }

def Profile (v : Verified source limits) (mode : WholePlan.Mode) (root : Nat)
    (rule : HeightRule := .three) (size : Nat := 512) (key : Int64 := 1) : Prop :=
  let h := v.snapshot.free.image.header
  WholePlan.modeOf h = mode ∧ h.pageSize = size ∧ h.reserved = 0 ∧
  v.raw.1 = key ∧ v.binding.tree.assembly.root = root ∧
  rule.accepts v.binding.tree.assembly.tree

instance (v : Verified source limits) (m : WholePlan.Mode) (r : Nat) (rule : HeightRule) (size : Nat)
    (key : Int64) : Decidable (Profile v m r rule size key) := by unfold Profile; infer_instance

structure Replay (before : Verified source limits) (output : Bytes) (into? : Option String)
    (rule : HeightRule := .three) (size : Nat := 512) (catalog : CatalogRule rule := .fixed) where
  inPlace : into? = none
  after : Verified output limits
  old : Profile before .off (catalog.root before) rule size catalog.key
  fresh : Profile after .incremental 3 rule size
  geometry : Options.geometry {} before.db.image.header = .ok (size, 0)
  transition : InPlace.Transition (catalog.plan before) after.db
  names : after.binding.names = before.binding.names
  records : after.binding.tree.assembly.entries = before.binding.tree.assembly.entries
  declared : after.rows = before.rows

/-- Fixed NONE → INCREMENTAL request without resize. The caller supplies
the actual INTO intent and the immutable post-PRAGMA preimage. -/
def replayCatalog {rule : HeightRule} (catalog : CatalogRule rule) (pages : PageSizeRule rule)
    (before : Verified source limits) (output : Bytes) (into? : Option String) :
    Except Failure (Replay before output into? rule (pages.size before.db.image.header) catalog) := do
  let size := pages.size before.db.image.header
  if hi : into? = none then
    match hg : Options.geometry {} before.db.image.header with
    | .error e => throw (.header e)
    | .ok geometry =>
      if hs : Profile before .off (catalog.root before) rule size catalog.key ∧ geometry = (size, 0) then
        let after ← verify output limits
        if ht : Profile after .incremental 3 rule size then
          if h : InPlace.Transition (catalog.plan before) after.db ∧
              after.binding.names = before.binding.names ∧
              after.binding.tree.assembly.entries = before.binding.tree.assembly.entries ∧
              after.rows = before.rows then
            return ⟨hi, after, hs.1, ht, hs.2 ▸ hg, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
          else throw .transition
        else throw .profile
      else throw .profile
  else throw .into

/-- Original key 1 and source root 2. -/
def replaySized {rule : HeightRule} (pages : PageSizeRule rule) (before : Verified source limits)
    (output : Bytes) (into? : Option String) :
    Except Failure (Replay before output into? rule (pages.size before.db.image.header)) :=
  replayCatalog .fixed pages before output into?

/-- Original 512-byte entry point for either height rule. -/
def replayWith (rule : HeightRule) (before : Verified source limits) (output : Bytes)
    (into? : Option String) : Except Failure (Replay before output into? rule) :=
  replaySized (.fixed512 rule) before output into?

/-- Original three-level entry point. -/
def replay (before : Verified source limits) (output : Bytes) (into? : Option String) :
    Except Failure (Replay before output into?) :=
  replayWith .three before output into?

end Silmaril.Formats.Sqlite.Vacuum.Clustered
