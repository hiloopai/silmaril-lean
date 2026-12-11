module

public import Silmaril.Formats.Sqlite.Vacuum.Clustered.Defs
public import Silmaril.Formats.Sqlite.Integrity.Clustered.Thms
import Silmaril.Proofs.Formats.Sqlite.Vacuum.Clustered

public section
namespace Silmaril.Formats.Sqlite.Vacuum.Clustered

open Schema.Clustered (OrderedKeys UniqueKeys row?)
variable {source output : Bytes} {limits : BTree.Wire.Tree.Limits}
  {before : Verified source limits} {into? : Option String} {rule : HeightRule} {size : Nat}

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

/-- The shared validator found a uniform leaf depth within its bound. -/
theorem Verified.height (v : Verified source limits) :
    ∃ h, Integrity.WholeImage.height? Integrity.Tree.maxLevels v.binding.tree.assembly.tree = some h ∧
      0 < h ∧ h ≤ Integrity.Tree.maxLevels :=
  Proofs.Formats.Sqlite.Vacuum.Clustered.height v

/-- Every interior and leaf cell contributes one entry, with multiplicity.
Preorder page slots and traversal order can differ. No slot projects to none. -/
theorem Verified.complete (v : Verified source limits) {mode : WholePlan.Mode} {root : Nat}
    (h : Profile v mode root .validated size) :
    (v.binding.tree.assembly.entries.map some).Perm
      (v.binding.tree.assembly.tree.pagesEvidence.flatMap fun p => p.cells.map BTree.Wire.Tree.cellEntry?) :=
  Proofs.Formats.Sqlite.Vacuum.Clustered.complete v h.2.2.2.2.2

/-- Page placement and depth may change. The ordered equality is c.records. -/
theorem Replay.cells (c : Replay before output into? .validated size) :
    (c.after.binding.tree.assembly.tree.pagesEvidence.flatMap fun p => p.cells.map BTree.Wire.Tree.cellEntry?).Perm
      (before.binding.tree.assembly.tree.pagesEvidence.flatMap fun p => p.cells.map BTree.Wire.Tree.cellEntry?) := by
  have h := c.after.complete c.fresh
  rw [c.records] at h
  exact h.symm.trans (before.complete c.old)

theorem Replay.mapped (c : Replay before output into? rule size) :
    Integrity.PointerMap.Agrees c.after.db.image c.after.snapshot.claims
      (Integrity.WholeImage.edgesOf c.after.snapshot.forest.trees) := by
  apply c.after.snapshot.mapped
  have h := c.fresh.1
  cases e : c.after.snapshot.free.image.header.autoVacuum <;> simp [WholePlan.modeOf, e] at *

theorem Replay.pageSize (c : Replay before output into? rule size) :
    File.validPageSize before.db.image.header.pageSize = true ∧
      c.after.db.image.header.pageSize = before.db.image.header.pageSize :=
  ⟨Proofs.Formats.Sqlite.Vacuum.Clustered.legal c.geometry, c.transition.2.1⟩

/-- The sole allocated root agrees with the independently bound output. -/
theorem Replay.allocation (c : Replay before output into? rule size) :
    let h := WholePlan.targetHeader before.db .incremental
    h.largestRoot = c.after.binding.tree.assembly.root ∧
      pageAddress h 2 = c.after.binding.tree.assembly.root := by
  rw [c.fresh.2.2.2.2.1]
  exact Proofs.Formats.Sqlite.Vacuum.Clustered.allocation before c.pageSize.1

theorem Replay.catalogRoots (c : Replay before output into? rule size) :
    before.binding.root.toInt = 2 ∧ c.after.binding.root.toInt = 3 := by
  have a := before.binding.rooted.2.symm.trans c.old.2.2.2.2.1
  have b := c.after.binding.rooted.2.symm.trans c.fresh.2.2.2.2.1
  omega

/-- Derived from the output catalog, same-image claims and checked map. -/
theorem Replay.rootEntry (c : Replay before output into? rule size) :
    c.after.db.image.header.largestRoot = c.after.binding.tree.assembly.root ∧
      File.pointerEntry? c.after.db.image c.after.binding.tree.assembly.root = some ⟨.root, 0⟩ :=
  Proofs.Formats.Sqlite.Vacuum.Clustered.mapped_root c.after c.mapped.autoVacuum

theorem Replay.table (c : Replay before output into? rule size) :
    c.after.binding.names.table = before.binding.names.table :=
  congrArg Schema.Clustered.Names.table c.names

/-- Including records that moved between interior and leaf pages. -/
theorem Replay.rows (c : Replay before output into? rule size) :
    List.Forall₂ (fun e r => row? e = some r) c.after.binding.tree.assembly.entries before.rows := by
  rw [c.records]
  exact (before.binding.rows_iff _).mp before.projected

theorem Replay.lookup (c : Replay before output into? rule size) (b a : Int64) :
    c.after.rows.find? (fun r => r.b == b && r.a == a) =
      before.rows.find? (fun r => r.b == b && r.a == a) := by
  rw [c.declared]

private theorem same_records (v w : Verified output limits) :
    v.binding.tree.assembly.entries = w.binding.tree.assembly.entries := by
  have h := congrArg (fun s : Integrity.WholeImage.Snapshot output limits =>
    s.forest.objects.map (·.2.assembly.entries)) (Except.ok.inj (v.read.symm.trans w.read))
  simpa [v.binding.sole, w.binding.sole] using h

/-- Even a verified image with one changed raw record cannot replay. -/
theorem reject_records_sized (pages : PageSizeRule rule) (v : Verified output limits)
    (changed : v.binding.tree.assembly.entries ≠ before.binding.tree.assembly.entries) :
    ∃ why, replaySized pages before output into? = .error why := by
  cases replaySized pages before output into? with
  | error e => exact ⟨e, rfl⟩
  | ok c => exact (changed ((same_records v c.after).trans c.records)).elim

theorem reject_output_sized (pages : PageSizeRule rule)
    (h : Integrity.Clustered.run output .full .unlimited limits ≠ .ok ⟨[], 0⟩) :
    ∃ why, replaySized pages before output into? = .error why := by
  cases replaySized pages before output into? with
  | error e => exact ⟨e, rfl⟩
  | ok c => exact (h c.after.pass).elim

theorem reject_records_with (rule : HeightRule) (v : Verified output limits)
    (changed : v.binding.tree.assembly.entries ≠ before.binding.tree.assembly.entries) :
    ∃ why, replayWith rule before output into? = .error why :=
  reject_records_sized (.fixed512 rule) v changed

theorem reject_output_with (rule : HeightRule)
    (h : Integrity.Clustered.run output .full .unlimited limits ≠ .ok ⟨[], 0⟩) :
    ∃ why, replayWith rule before output into? = .error why :=
  reject_output_sized (.fixed512 rule) h

theorem reject_records (v : Verified output limits)
    (changed : v.binding.tree.assembly.entries ≠ before.binding.tree.assembly.entries) :
    ∃ why, replay before output into? = .error why :=
  reject_records_with .three v changed

theorem reject_output (h : Integrity.Clustered.run output .full .unlimited limits ≠ .ok ⟨[], 0⟩) :
    ∃ why, replay before output into? = .error why :=
  reject_output_with .three h

end Silmaril.Formats.Sqlite.Vacuum.Clustered
