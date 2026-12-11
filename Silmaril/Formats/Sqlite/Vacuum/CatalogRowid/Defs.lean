module

public import Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan.Defs

/-! Opt-in in-place replay for one gap in the signed sqlite_schema keys.
Neither the schema forest nor any user record is rewritten. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.CatalogRowid

open ResolvedPlan (Metadata Verified)
open Integrity.Resolved (Entry indexDef)
variable {source output : Bytes} {input obs : Metadata} {limits : BTree.Wire.Tree.Limits}

/-- Each bound index already has canonical SQL and ascending BINARY terms. -/
def allowedTail : List Entry → Bool
  | [] => true
  | [.index i] => (indexDef i.binding).columns == [0] && !(indexDef i.binding).unique
  | _ => false

def keys (o : Observation) : List Int :=
  o.objects.map (·.rowid.toInt)

def roots (db : Supported) : List Nat :=
  db.objects.map (·.schema.rootPage)

/-- Align the signed schema keys and roots in the raw projection with
the independently bound snapshot, in catalog order. -/
structure Profile (v : Verified source input limits) where
  table : Schema.LeafCatalog.Binding
  tail : List Entry
  entries : v.plan.entries = .table table :: tail
  allowed : allowedTail tail = true
  plain : table.alias? = none
  types : table.cols.map (·.type) = [.int]
  keyBinding : v.db.objects.map (fun o => some o.schema.rowid) =
    v.snapshot.forest.objects.map (·.1.rowid)
  rootBinding : roots v.db = v.plan.entries.map (·.object.row.rootPage)
  rollback : v.db.image.header.readVersion = 1 ∧ v.db.image.header.writeVersion = 1
  geometry : Options.geometry {} v.db.image.header = .ok (v.db.image.header.pageSize, 0)
  ordinary : WholePlan.modeOf v.db.image.header = .off ∧ v.db.image.header.reserved = 0

def profile? (v : Verified source input limits) : Option (Profile v) :=
  match he : v.plan.entries with
  | .table t :: rest =>
    let h := v.db.image.header
    match hg : Options.geometry {} h with
    | .error _ => none
    | .ok size =>
      if p : allowedTail rest = true ∧ t.alias? = none ∧ t.cols.map (·.type) = [.int] ∧
          v.db.objects.map (fun o => some o.schema.rowid) = v.snapshot.forest.objects.map (·.1.rowid) ∧
          roots v.db = v.plan.entries.map (·.object.row.rootPage) ∧
          (h.readVersion = 1 ∧ h.writeVersion = 1) ∧ size = (h.pageSize, 0) ∧
          (WholePlan.modeOf h = .off ∧ h.reserved = 0) then
        let ⟨allowed, plain, types, kb, rb, rollback, sizeEq, ordinary⟩ := p
        some ⟨t, rest, he, allowed, plain, types, kb, rb, rollback, sizeEq ▸ hg, ordinary⟩
      else none
  | _ => none

/-- Exactly one missing positive catalog key before the last object.
The output keys must be the one-based positions, with no partial change. -/
def OneGap (xs ys : List Int) : Prop :=
  (xs = [2] ∧ ys = [1]) ∨ ((xs = [2,3] ∨ xs = [1,3]) ∧ ys = [1,2])

instance (xs ys : List Int) : Decidable (OneGap xs ys) := by
  unfold OneGap
  infer_instance

/-- For comparison only. The signed catalog keys are checked separately
by OneGap. This leaves user keys and index suffixes in contents? intact. -/
def withoutKeys (o : Observation) : Observation :=
  { o with objects := o.objects.map fun e => { e with rowid := 0 } }

def Headers (a b : File.Header) : Prop :=
  b.pageSize = a.pageSize ∧ b.reserved = a.reserved ∧
  b.schemaCookie = (a.schemaCookie + 1) % 2^32 ∧
  b.changeCounter = (a.changeCounter + 1) % 2^32 ∧
  b.versionValidFor = b.changeCounter ∧ b.freelistCount = 0

instance (a b : File.Header) : Decidable (Headers a b) := by
  unfold Headers
  infer_instance

structure Candidate (before : Verified source input limits) (output : Bytes) (obs : Metadata)
    (into? : Option String) where
  inPlace : into? = none
  after : Verified output obs limits
  old : Profile before
  fresh : Profile after
  declarations : after.declarations = before.declarations
  columns : fresh.table.cols = old.table.cols
  gap : OneGap (keys before.db.observation) (keys after.db.observation)
  preserved : withoutKeys after.db.observation = withoutKeys before.db.observation
  headers : Headers before.db.image.header after.db.image.header

variable {before : Verified source input limits} {into? : Option String}

/-- Both maps come from the checked catalogs in object order. -/
def Candidate.keyMap (c : Candidate before output obs into?) : List (Int × Int) :=
  (keys before.db.observation).zip (keys c.after.db.observation)

def Candidate.rootMap (c : Candidate before output obs into?) : List (Nat × Nat) :=
  (roots before.db).zip (roots c.after.db)

inductive Failure where
  | into
  | profile
  | verification (why : ResolvedPlan.Failure)
  | transition
  deriving Repr

/-- The caller supplies the actual INTO intent and closed immutable images.
The same-image verifier retains every binding and full-check refusal. -/
def replay (before : Verified source input limits) (output : Bytes) (obs : Metadata)
    (into? : Option String) : Except Failure (Candidate before output obs into?) := do
  if hi : into? = none then
    let some old := profile? before | throw .profile
    let after ← (ResolvedPlan.verify output obs limits).mapError Failure.verification
    let some fresh := profile? after | throw .profile
    if h : after.declarations = before.declarations ∧ fresh.table.cols = old.table.cols ∧
        OneGap (keys before.db.observation) (keys after.db.observation) ∧
        withoutKeys after.db.observation = withoutKeys before.db.observation ∧
        Headers before.db.image.header after.db.image.header then
      let ⟨ddl, cols, gap, kept, headers⟩ := h
      return ⟨hi, after, old, fresh, ddl, cols, gap, kept, headers⟩
    else throw .transition
  else throw .into

end Silmaril.Formats.Sqlite.Vacuum.CatalogRowid
