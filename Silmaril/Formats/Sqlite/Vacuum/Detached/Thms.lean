module

public import Silmaril.Formats.Sqlite.Vacuum.Detached.Defs
public import Silmaril.Formats.Sqlite.Vacuum.Resize.Thms
import Silmaril.Proofs.Formats.Sqlite.Vacuum.Detached

public section
namespace Silmaril.Formats.Sqlite.Vacuum.Detached

variable {source output : Bytes} {limits : BTree.Wire.Tree.Limits}
  {before : Clustered.Verified source limits} {req : Request}

theorem Replay.full (r : Replay before output req) :
    Integrity.Clustered.run source .full .unlimited limits = .ok ⟨[], 0⟩ ∧
    Integrity.Clustered.run output .full .unlimited limits = .ok ⟨[], 0⟩ :=
  ⟨before.pass, r.after.pass⟩

/-- The image predicates may coincide if the source counter advances
to one. The actual INTO intent is required separately in all cases. -/
theorem Replay.inPlace_iff (r : Replay before output req) :
    InPlace.TransitionAt before.db r.after.db 1024 ↔
      (before.db.image.header.changeCounter + 1) % 2^32 = 1 := by
  unfold InPlace.TransitionAt
  exact ⟨fun h => h.2.2.2.2.1.symm.trans r.transition.2.2.2.2.1,
    fun h => by rw [h]; exact r.transition⟩

theorem Replay.mapped (r : Replay before output req) :
    Integrity.PointerMap.Agrees r.after.db.image r.after.snapshot.claims
      (Integrity.WholeImage.edgesOf r.after.snapshot.forest.trees) := by
  apply r.after.snapshot.mapped
  have h := r.fresh.1
  cases e : r.after.snapshot.free.image.header.autoVacuum <;> simp [WholePlan.modeOf, e] at *

theorem Replay.rootEntry (r : Replay before output req) :
    r.after.db.image.header.largestRoot = 3 ∧
      File.pointerEntry? r.after.db.image 3 = some ⟨.root, 0⟩ := by
  have h := r.after.mappedRoot r.mapped.autoVacuum
  rwa [r.fresh.2.2.2.2.1] at h

/-- Multiplicity across interior and leaf slots, in addition to r.records. -/
theorem Replay.cells (r : Replay before output req) :
    (r.after.binding.tree.assembly.tree.pagesEvidence.flatMap fun p => p.cells.map BTree.Wire.Tree.cellEntry?).Perm
      (before.binding.tree.assembly.tree.pagesEvidence.flatMap fun p => p.cells.map BTree.Wire.Tree.cellEntry?) := by
  have h := r.after.complete r.fresh
  rw [r.records] at h
  exact h.symm.trans (before.complete r.intent.geometry.1)

/-- Both successful native builders finish the very same mapped bytes. -/
theorem Candidate.sameFrame (d : Candidate source limits req) (i : Resize.Candidate source limits req.options none) :
    ∃ mapped, d.bytes = stampHeader 1 (some writerVersion) mapped ∧
      i.bytes = InPlace.advanceCounter i.before.db.image.header.changeCounter mapped :=
  Proofs.Formats.Sqlite.Vacuum.Detached.sameFrame d i

end Silmaril.Formats.Sqlite.Vacuum.Detached
