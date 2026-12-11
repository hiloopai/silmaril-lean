module

public import Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan.Defs
public import Silmaril.Formats.Sqlite.Integrity.Resolved.Thms

public section
namespace Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan

open Integrity
variable {file output : Bytes} {input obs : Metadata} {limits : BTree.Wire.Tree.Limits}

/-- The header used to compare geometry comes from this exact byte string. -/
theorem Verified.parsed (v : Verified file input limits) :
    File.parse? file = some v.db.image := by
  have h := v.decoded
  simp only [WholePlan.project, bind, Except.bind, pure, Except.pure] at h
  repeat' first | contradiction | rw [← Except.ok.inj h]; exact v.snapshot.parsed | split at h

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

variable {target : WholePlan.Mode} {pageSize? : Option Nat}

/-- Relocation preserves exactly the SQL-to-definition interpretation.
Physical roots remain separately bound to their own image. -/
theorem Candidate.interpretation {before : Verified file input limits}
    (c : Candidate before output obs target pageSize?) (sql : String) (d : Definition) :
    c.after.plan.schema.interp sql = some d ↔ before.plan.schema.interp sql = some d := by
  rw [c.after.interprets, before.interprets, c.declarations]

/-- A mismatch in the multiset of current index records rules out
every replay candidate, even if the input metadata passed. -/
theorem reject_mode_records (before : Verified file input limits)
    {s : WholeImage.Snapshot output limits} (h : WholeImage.read output limits = .ok s)
    (stale : ¬ (Resolved.indexRecords s).Perm (obs.map Schema.IndexMetadata.Observation.catalog)) :
    ∃ e, replayMode before output obs target pageSize? = .error e := by
  cases replayMode before output obs target pageSize? with
  | error e => exact ⟨e, rfl⟩
  | ok c => exact (stale ((Except.ok.inj (c.after.read.symm.trans h)) ▸ c.after.plan.index_records)).elim

theorem reject_records (before : Verified file input limits)
    {s : WholeImage.Snapshot output limits} (h : WholeImage.read output limits = .ok s)
    (stale : ¬ (Resolved.indexRecords s).Perm (obs.map Schema.IndexMetadata.Observation.catalog)) :
    ∃ e, replay before output obs = .error e :=
  reject_mode_records before h stale

/-- Even a clean file cannot pass for a different effective target. -/
theorem reject_target (before : Verified file input limits)
    {image : File.Image} (h : File.parse? output = some image)
    (wrong : ¬ (image.header.pageSize = WholePlan.requestedSize before.db.image.header pageSize? ∧
      WholePlan.modeOf image.header = target)) :
    ∃ e, replayMode before output obs target pageSize? = .error e := by
  cases replayMode before output obs target pageSize? with
  | error e => exact ⟨e, rfl⟩
  | ok c => exact (wrong (Option.some.inj (c.after.parsed.symm.trans h) ▸ ⟨c.preserved.2.1, c.mode⟩)).elim

end Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan
