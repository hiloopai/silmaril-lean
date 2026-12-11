module

public import Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan.Defs

/-! Opt-in comparison of two closed images. The two CREATE scans in
SQLite 3.54.1 have no ORDER BY. This relation checks the result of
forward scans without assuming that every VACUUM uses them. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.CatalogOrder

open ResolvedPlan (Metadata Verified)
open Integrity.Resolved (Entry)
open File.LeafCatalog (Column)
variable {source output : Bytes} {input obs : Metadata} {limits : BTree.Wire.Tree.Limits}

/-- Only the signed catalog key and physical root are outside this identity.
Index columns here describe the bound owner. Records include rowid suffixes. -/
structure Identity where
  kind : String
  name : String
  owner : String
  sql : String
  definition : Integrity.Definition
  columns : List Column
  contents : Contents
  deriving DecidableEq

structure Slot where
  key : Int64
  root : Nat
  identity : Identity
  deriving DecidableEq

def Slot.signed (s : Slot) : Int := s.key.toInt

def Slot.raw (s : Slot) : CatalogEntry :=
  let a := s.identity
  ⟨s.key, a.kind, a.name, a.owner, some a.sql, some a.contents⟩

def Slot.table (s : Slot) : Bool :=
  match s.identity.definition with
  | .table _ => true
  | .index _ => false

def columns : Entry → List Column
  | .table t => t.cols
  | .index i => i.owner.cols

/-- Plan.coverage pairs these exact cells and assemblies with declarations.
Profile checks the key (including presence) and lossless raw projection. -/
def slots (v : Verified source input limits) : List Slot :=
  v.snapshot.forest.objects.zipWith (fun (cell, tree) e =>
    let r := e.object.row
    ⟨cell.rowid.getD 0, r.rootPage,
      ⟨r.type, r.name, r.tableName, r.sql, e.object.definition, columns e,
        WholePlan.contents tree.assembly⟩⟩) v.plan.entries

def grouped (xs : List Slot) : List Slot :=
  xs.filter Slot.table ++ xs.filter (!·.table)

def dense : List Int := (List.range 7).map fun (i : Nat) => (i : Int) + 1

/-- Catalog lookups are observable even when all user records agree. -/
def lookup (xs : List Slot) (key : Int) : Option Slot :=
  xs.find? (·.signed == key)

open Silmaril.SQLite.Relational (StrictType)

abbrev Shape := List StrictType × Option Nat

def tableShape (t : Schema.LeafCatalog.Binding) : Shape :=
  (t.cols.map (·.type), t.alias?.map Fin.val)

def indexShape : Entry → Option (Shape × List Nat × Bool)
  | .table _ => none
  | .index i =>
    let d := Integrity.Resolved.indexDef i.binding
    some (tableShape i.owner, d.columns, d.unique)

/-- Exactly one table of each tested shape. Both indexes on the aliased
table have that same bound owner. Names and catalog positions are variable. -/
def supported (es : List Entry) : Bool :=
  let t : Shape := ([.integer, .int, .integer], some 0)
  let u : Shape := ([.int, .real], none)
  let ts := es.filterMap Entry.table?
  ts.all (fun b => b.cols.all (!·.notNull)) &&
    decide ((ts.map tableShape).Perm [t, u, ([.text, .any, .blob], none), ([.int], none)]) &&
    decide ((es.filterMap indexShape).Perm [(t, [1, 2], true), (t, [2], false), (u, [0], false)])

def Profile (v : Verified source input limits) : Prop :=
  let xs := slots v
  let h := v.db.image.header
  supported v.plan.entries = true ∧ xs.map Slot.signed = dense ∧
  xs.map (fun s => some s.key) = v.snapshot.forest.objects.map (·.1.rowid) ∧
  xs.map Slot.raw = v.db.observation.objects ∧
  xs.map Slot.root = v.db.objects.map (·.schema.rootPage) ∧
  h.readVersion = 1 ∧ h.writeVersion = 1 ∧ h.pageSize = 512 ∧ h.reserved = 0

instance (v : Verified source input limits) : Decidable (Profile v) := by
  unfold Profile; infer_instance

/-- All non-catalog observation fields and all TransitionAt header checks. -/
def Headers (before after : Supported) : Prop :=
  let a := before.image.header
  let b := after.image.header
  { after.observation with objects := [] } = { before.observation with objects := [] } ∧
  b.pageSize = a.pageSize ∧ b.reserved = a.reserved ∧
  b.schemaCookie = (a.schemaCookie + 1) % 2^32 ∧
  b.changeCounter = (a.changeCounter + 1) % 2^32 ∧
  b.versionValidFor = b.changeCounter ∧ b.freelistCount = 0

instance (before after : Supported) : Decidable (Headers before after) := by
  unfold Headers; infer_instance

structure Candidate (before : Verified source input limits) (output : Bytes) (obs : Metadata)
    (into? : Option String) where
  inPlace : into? = none
  after : Verified output obs limits
  old : Profile before
  fresh : Profile after
  geometry : Options.geometry {} before.db.image.header = .ok (512, 0)
  sourceMode : WholePlan.modeOf before.db.image.header = .off
  targetMode : WholePlan.modeOf after.db.image.header = .incremental
  headers : Headers before.db after.db
  ordered : (slots after).map Slot.identity = (grouped (slots before)).map Slot.identity

variable {before : Verified source input limits} {into? : Option String}

/-- In target order, each pair carries the two signed keys and physical roots. -/
def Candidate.pairs (c : Candidate before output obs into?) : List (Slot × Slot) :=
  (grouped (slots before)).zip (slots c.after)

def Candidate.keyMap (c : Candidate before output obs into?) : List (Int × Int) :=
  c.pairs.map fun (a, b) => (a.signed, b.signed)

inductive Failure where
  | into
  | profile
  | verification (why : ResolvedPlan.Failure)
  | transition
  deriving Repr

/-- Fixed request, in-place NONE → INCREMENTAL without resize.
The caller must supply the actual INTO intent and fresh output metadata. -/
def replay (before : Verified source input limits) (output : Bytes) (obs : Metadata)
    (into? : Option String) : Except Failure (Candidate before output obs into?) := do
  if hi : into? = none then
    match hg : Options.geometry {} before.db.image.header with
    | .error _ => throw .profile
    | .ok size =>
      if hs : size = (512, 0) ∧ Profile before ∧ WholePlan.modeOf before.db.image.header = .off then
        let after ← (ResolvedPlan.verify output obs limits).mapError Failure.verification
        if ht : Profile after ∧ WholePlan.modeOf after.db.image.header = .incremental then
          if h : Headers before.db after.db ∧
              (slots after).map Slot.identity = (grouped (slots before)).map Slot.identity then
            return ⟨hi, after, hs.2.1, ht.1, hs.1 ▸ hg, hs.2.2, ht.2, h.1, h.2⟩
          else throw .transition
        else throw .profile
      else throw .profile
  else throw .into

end Silmaril.Formats.Sqlite.Vacuum.CatalogOrder
