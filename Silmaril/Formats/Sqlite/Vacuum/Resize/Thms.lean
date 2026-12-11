module

public import Silmaril.Formats.Sqlite.Vacuum.Resize.Prepare
public import Silmaril.Formats.Sqlite.Vacuum.Clustered.Thms
import Silmaril.Proofs.Formats.Sqlite.Vacuum.Resize

public section
namespace Silmaril.Formats.Sqlite.Vacuum.Resize

variable {source output : Bytes} {limits : BTree.Wire.Tree.Limits}
  {before : Clustered.Verified source limits} {opt : Options} {into? : Option String}

/-- Applies to each parsed image in its own geometry. -/
theorem frame (v : Clustered.Verified source limits) :
    let i := v.db.image
    source.length = i.pageCount * i.header.pageSize ∧ i.header.lockPage ∉ v.snapshot.claims.pages :=
  Proofs.Formats.Sqlite.Vacuum.Resize.frame v

theorem Request.allocation (req : Request before opt into?) :
    let h := target before
    h.largestRoot = 3 ∧ pageAddress h 2 = 3 ∧ h.usableSize = 1024 ∧ h.lockPage = 1048577 :=
  Proofs.Formats.Sqlite.Vacuum.Resize.allocation req

/-- The nominal map coincides with the pending-byte page. The map moves
one page forward and the ordinary allocation skips both. -/
theorem Request.pending (req : Request before opt into?) :
    let h := target before
    pageAddress h 1043461 = 1048576 ∧ pageAddress h 1043462 = 1048579 ∧
      File.pointerMapPage h 1048579 = 1048578 := by
  obtain ⟨hl, _, hu, hk⟩ := req.allocation
  simp [pageAddress, File.pointerMapPage, File.Header.autoVacuum, hl, hu, hk]

theorem Replay.geometry (r : Replay before output opt into?) :
    let s := before.db.image.header
    let t := r.after.db.image.header
    s.usableSize = 512 ∧ s.lockPage = 2097153 ∧
    t.usableSize = 1024 ∧ t.lockPage = 1048577 ∧ t.usableSize / 5 + 1 = 205 := by
  simp [Clustered.Verified.db, File.Header.usableSize, File.Header.lockPage,
    r.request.old.2.1, r.request.old.2.2.1, r.fresh.2.1, r.fresh.2.2.1]

/-- Even an accepted resize cannot satisfy the original same-size relation. -/
theorem Replay.changed (r : Replay before output opt into?) :
    ¬ InPlace.Transition before.db r.after.db := by
  intro h
  have eq : 1024 = 512 := r.fresh.2.1.symm.trans (h.2.1.trans r.request.old.2.1)
  contradiction

theorem Replay.mapped (r : Replay before output opt into?) :
    Integrity.PointerMap.Agrees r.after.db.image r.after.snapshot.claims
      (Integrity.WholeImage.edgesOf r.after.snapshot.forest.trees) := by
  apply r.after.snapshot.mapped
  have h := r.fresh.1
  cases e : r.after.snapshot.free.image.header.autoVacuum <;> simp [WholePlan.modeOf, e] at *

theorem Replay.rootEntry (r : Replay before output opt into?) :
    r.after.db.image.header.largestRoot = 3 ∧
      File.pointerEntry? r.after.db.image 3 = some ⟨.root, 0⟩ := by
  have h := r.after.mappedRoot r.mapped.autoVacuum
  rwa [r.fresh.2.2.2.2.1] at h

/-- Placement can change between levels. Ordered record equality is r.records. -/
theorem Replay.cells (r : Replay before output opt into?) :
    (r.after.binding.tree.assembly.tree.pagesEvidence.flatMap fun p => p.cells.map BTree.Wire.Tree.cellEntry?).Perm
      (before.binding.tree.assembly.tree.pagesEvidence.flatMap fun p => p.cells.map BTree.Wire.Tree.cellEntry?) := by
  have h := r.after.complete r.fresh
  rw [r.records] at h
  exact h.symm.trans (before.complete r.request.old)

end Silmaril.Formats.Sqlite.Vacuum.Resize
