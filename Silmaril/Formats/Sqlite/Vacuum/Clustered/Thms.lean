module

public import Silmaril.Formats.Sqlite.Vacuum.Clustered.Defs
public import Silmaril.Formats.Sqlite.Integrity.Clustered.Thms

public section
namespace Silmaril.Formats.Sqlite.Vacuum.Clustered

open Schema.Clustered (OrderedKeys UniqueKeys row?)
variable {source output : Bytes} {limits : BTree.Wire.Tree.Limits}
  {before : Verified source limits} {into? : Option String}

theorem Verified.parsed (v : Verified source limits) : File.parse? source = some v.db.image :=
  v.snapshot.parsed

theorem Verified.owned (v : Verified source limits) :
    Integrity.Ownership.Exact (.ofImage v.db.image) v.snapshot.claims :=
  v.snapshot.owned

theorem Verified.full (v : Verified source limits) :
    Integrity.Clustered.check v.binding .full .unlimited = .ok ⟨[], 0⟩ := by
  rw [Integrity.Clustered.check_projected v.binding v.projected, v.report]

theorem Verified.pass (v : Verified source limits) :
    Integrity.Clustered.run source .full .unlimited limits = .ok ⟨[], 0⟩ :=
  (Integrity.Clustered.check_eq_run v.read v.bound .full .unlimited).symm.trans v.full

theorem Verified.keys (v : Verified source limits) : OrderedKeys v.rows ∧ UniqueKeys v.rows :=
  (Integrity.Clustered.full_iff v.binding v.projected .unlimited).mp v.full

theorem Replay.mapped (c : Replay before output into?) :
    Integrity.PointerMap.Agrees c.after.db.image c.after.snapshot.claims
      (Integrity.WholeImage.edgesOf c.after.snapshot.forest.trees) := by
  apply c.after.snapshot.mapped
  have h := c.fresh.1
  cases e : c.after.snapshot.free.image.header.autoVacuum <;> simp [WholePlan.modeOf, e] at *

theorem Replay.table (c : Replay before output into?) :
    c.after.binding.names.table = before.binding.names.table :=
  congrArg Schema.Clustered.Names.table c.names

/-- Including records that moved between interior and leaf pages. -/
theorem Replay.rows (c : Replay before output into?) :
    List.Forall₂ (fun e r => row? e = some r) c.after.binding.tree.assembly.entries before.rows := by
  rw [c.records]
  exact (before.binding.rows_iff _).mp before.projected

theorem Replay.lookup (c : Replay before output into?) (b a : Int64) :
    c.after.rows.find? (fun r => r.b == b && r.a == a) =
      before.rows.find? (fun r => r.b == b && r.a == a) := by
  rw [c.declared]

private theorem same_records (v w : Verified output limits) :
    v.binding.tree.assembly.entries = w.binding.tree.assembly.entries := by
  have h := congrArg (fun s : Integrity.WholeImage.Snapshot output limits =>
    s.forest.objects.map (·.2.assembly.entries)) (Except.ok.inj (v.read.symm.trans w.read))
  simpa [v.binding.sole, w.binding.sole] using h

/-- Even a verified image with one changed raw record cannot replay. -/
theorem reject_records (v : Verified output limits)
    (changed : v.binding.tree.assembly.entries ≠ before.binding.tree.assembly.entries) :
    ∃ why, replay before output into? = .error why := by
  cases replay before output into? with
  | error e => exact ⟨e, rfl⟩
  | ok c => exact (changed ((same_records v c.after).trans c.records)).elim

theorem reject_output (h : Integrity.Clustered.run output .full .unlimited limits ≠ .ok ⟨[], 0⟩) :
    ∃ why, replay before output into? = .error why := by
  cases replay before output into? with
  | error e => exact ⟨e, rfl⟩
  | ok c => exact (h c.after.pass).elim

end Silmaril.Formats.Sqlite.Vacuum.Clustered
