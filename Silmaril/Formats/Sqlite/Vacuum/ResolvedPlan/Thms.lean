module

public import Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan.Defs
public import Silmaril.Formats.Sqlite.Integrity.Resolved.Thms

public section
namespace Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan

open Integrity
variable {file output : Bytes} {input obs : Metadata} {limits : BTree.Wire.Tree.Limits}

theorem Verified.pass (v : Verified file input limits) :
    WholeImage.run v.plan.schema file .full .unlimited limits = .ok ⟨[], 0⟩ :=
  (v.plan.check_eq_run v.read .full .unlimited).symm.trans v.full

theorem Verified.resolved_pass (v : Verified file input limits) :
    Resolved.run file input .full .unlimited limits = .ok ⟨[], 0⟩ :=
  (Resolved.pass_iff file input .full .unlimited limits).mpr
    ⟨v.snapshot, v.read, v.plan, v.bound, v.full⟩

theorem Verified.logical (v : Verified file input limits) :
    ∃ c, WholeImage.inspect v.plan.schema v.snapshot = .ok c ∧
      c.snapshot = v.snapshot ∧ WholeImage.Full v.plan.schema c.tables :=
  (v.plan.check_pass_iff .full .unlimited).mp v.full

theorem Verified.interprets (v : Verified file input limits) (sql : String) (d : Definition) :
    v.plan.schema.interp sql = some d ↔ (sql, d) ∈ v.declarations := by
  rw [v.plan.interpretation_iff]
  simp [Verified.declarations]

/-- Relocation preserves exactly the SQL-to-definition interpretation.
Physical roots remain separately bound to their own image. -/
theorem Candidate.interpretation {before : Verified file input limits}
    (c : Candidate before output obs) (sql : String) (d : Definition) :
    c.after.plan.schema.interp sql = some d ↔ before.plan.schema.interp sql = some d := by
  rw [c.after.interprets, before.interprets, c.declarations]

/-- A mismatch in the multiset of current index records rules out
every replay candidate, even if the input metadata passed. -/
theorem reject_records (before : Verified file input limits)
    {s : WholeImage.Snapshot output limits} (h : WholeImage.read output limits = .ok s)
    (stale : ¬ (Resolved.indexRecords s).Perm (obs.map Schema.IndexMetadata.Observation.catalog)) :
    ∃ e, replay before output obs = .error e := by
  cases replay before output obs with
  | error e => exact ⟨e, rfl⟩
  | ok c => exact (stale ((Except.ok.inj (c.after.read.symm.trans h)) ▸ c.after.plan.index_records)).elim

end Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan
