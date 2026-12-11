module

public import Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan.Defs

/-! Opt-in replay of dense implicit keys on closed rollback snapshots.
The exact replay contract remains separate. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.DenseRowid

open ResolvedPlan (Verified Metadata)
variable {source output : Bytes} {input obs : Metadata} {limits : BTree.Wire.Tree.Limits}

/-- Check the complete bound plan and the matching raw projection.
The single catalog entry rules out indexes even if no metadata was supplied. -/
structure Single (v : Verified source input limits) where
  table : Schema.LeafCatalog.Binding
  entries : v.plan.entries = [.table table]
  plain : table.alias? = none
  types : table.cols.map (·.type) = [.int]
  entry : CatalogEntry
  catalog : v.db.observation.objects = [entry]
  rows : Rows
  contents : entry.contents? = some (.table rows)
  rollback : v.db.image.header.readVersion = 1 ∧ v.db.image.header.writeVersion = 1
  geometry : Options.geometry {} v.db.image.header = .ok (v.db.image.header.pageSize, 0)
  ordinary : WholePlan.modeOf v.db.image.header = .off ∧ v.db.image.header.reserved = 0

def single? (v : Verified source input limits) : Option (Single v) :=
  match he : v.plan.entries, hc : v.db.observation.objects with
  | [.table t], [e] => match hr : e.contents? with
    | some (.table rows) =>
      let h := v.db.image.header
      match hg : Options.geometry {} h with
      | .error _ => none
      | .ok size =>
        if p : t.alias? = none ∧ t.cols.map (·.type) = [.int] ∧
            (h.readVersion = 1 ∧ h.writeVersion = 1) ∧ size = (h.pageSize, 0) ∧
            (WholePlan.modeOf h = .off ∧ h.reserved = 0) then
          let ⟨plain, types, rollback, geometry, ordinary⟩ := p
          some ⟨t, he, plain, types, e, hc, rows, hr, rollback, geometry ▸ hg, ordinary⟩
        else none
    | _ => none
  | _, _ => none

/-- Compare signed keys against mathematical ranks without narrowing casts.
Keep the payload at every position, including duplicate occurrences. -/
def Ranked (xs ys : Rows) : Prop :=
  xs.length < 2^63 ∧ (xs.map (·.1.toInt)).IsChain (· < ·) ∧
  ys.map (fun r => (r.1.toInt, r.2)) = (xs.zipIdx 1).map (fun p => ((p.2 : Int), p.1.2))

instance (xs ys : Rows) : Decidable (Ranked xs ys) := by
  unfold Ranked
  infer_instance

/-- Exactly the remaining conjuncts of InPlace.Transition at unchanged size. -/
def Headers (a b : File.Header) : Prop :=
  b.pageSize = a.pageSize ∧ b.reserved = a.reserved ∧
  b.schemaCookie = (a.schemaCookie + 1) % 2^32 ∧
  b.changeCounter = (a.changeCounter + 1) % 2^32 ∧
  b.versionValidFor = b.changeCounter ∧ b.freelistCount = 0

instance (a b : File.Header) : Decidable (Headers a b) := by
  unfold Headers
  infer_instance

/-- Change only the table contents of the observation. Catalog rowids stay exact. -/
def Single.withRows {v : Verified source input limits} (s : Single v) (ys : Rows) : Observation :=
  { v.db.observation with objects := [{ s.entry with contents? := some (.table ys) }] }

structure Candidate (before : Verified source input limits) (output : Bytes) (obs : Metadata)
    (into? : Option String) where
  inPlace : into? = none
  after : Verified output obs limits
  old : Single before
  fresh : Single after
  declarations : after.declarations = before.declarations
  columns : fresh.table.cols = old.table.cols
  ranked : Ranked old.rows fresh.rows
  observation : after.db.observation = old.withRows fresh.rows
  headers : Headers before.db.image.header after.db.image.header

inductive Failure where
  | into
  | profile
  | verification (why : ResolvedPlan.Failure)
  | transition
  deriving Repr

/-- Supply the resolved destination explicitly. File bytes cannot establish
which SQL statement ran. No proposal, SQL parsing or publication occurs. -/
def replay (before : Verified source input limits) (output : Bytes) (obs : Metadata)
    (into? : Option String) : Except Failure (Candidate before output obs into?) := do
  if hi : into? = none then
    let some old := single? before | throw .profile
    let after ← (ResolvedPlan.verify output obs limits).mapError Failure.verification
    let some fresh := single? after | throw .profile
    if h : after.declarations = before.declarations ∧ fresh.table.cols = old.table.cols ∧
        Ranked old.rows fresh.rows ∧ after.db.observation = old.withRows fresh.rows ∧
        Headers before.db.image.header after.db.image.header then
      let ⟨ddl, cols, ranked, observed, headers⟩ := h
      return ⟨hi, after, old, fresh, ddl, cols, ranked, observed, headers⟩
    else throw .transition
  else throw .into

end Silmaril.Formats.Sqlite.Vacuum.DenseRowid
