module

public import Silmaril.Formats.Sqlite.Vacuum.TwoRoot.Prepare
public import Silmaril.Formats.Sqlite.Vacuum.Clustered.Thms
public import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Order.Thms
import Silmaril.Proofs.Formats.Sqlite.Vacuum.TwoRoot

public section
namespace Silmaril.Formats.Sqlite.Vacuum.TwoRoot

open BTree.Wire.Tree (Assembly Limits cellEntry?)
variable {file output : Bytes} {limits : Limits} {side : Side}

theorem Certificate.parsed (v : Certificate file limits side) :
    File.parse? file = some v.db.image := v.snapshot.parsed

theorem Certificate.owned (v : Certificate file limits side) :
    Integrity.Ownership.Exact (.ofImage v.db.image) v.snapshot.claims := v.snapshot.owned

theorem Certificate.disjoint (v : Certificate file limits side) :
    let a := v.binding.owner.primary.tree.assembly
    let j := v.binding.secondary.tree.assembly
    ∀ p ∈ a.root :: a.treeClaim.pages, p ∉ j.root :: j.treeClaim.pages :=
  Proofs.Formats.Sqlite.Vacuum.TwoRoot.disjoint v

/-- Multiplicity over every slot, including interior cells. -/
def cells (a : Assembly) : List (Option BTree.Wire.Tree.Entry) :=
  a.tree.pagesEvidence.flatMap fun p => p.cells.map cellEntry?

def Complete (a : Assembly) : Prop := (a.entries.map some).Perm (cells a)

theorem Certificate.complete (v : Certificate file limits side) :
    Complete v.binding.owner.primary.tree.assembly ∧ Complete v.binding.secondary.tree.assembly :=
  ⟨Clustered.completeTree _ v.primarySlots, Clustered.completeTree _ v.secondarySlots⟩

private theorem preserved {a b : Assembly} (ha : Complete a) (hb : Complete b)
    (h : b.entries = a.entries) : (cells b).Perm (cells a) := by
  unfold Complete at hb
  rw [h] at hb
  exact hb.symm.trans ha

/-- Page layout can change. Each role retains its own multiset of physical cell records. -/
theorem Replay.preservesCells {before : Certificate file limits .source} {into? : Option String}
    (r : Replay before output into?) :
    (cells r.after.binding.owner.primary.tree.assembly).Perm (cells before.binding.owner.primary.tree.assembly) ∧
    (cells r.after.binding.secondary.tree.assembly).Perm (cells before.binding.secondary.tree.assembly) :=
  ⟨preserved before.complete.1 r.after.complete.1 r.primary,
   preserved before.complete.2 r.after.complete.2 r.secondary⟩

theorem Certificate.keys (v : Certificate file limits side) :
    Schema.Clustered.OrderedKeys v.rows ∧ Schema.Clustered.UniqueKeys v.rows :=
  (Integrity.Clustered.trace_empty _ _).mp v.primary

/-- Sorting describes the accepted traversal. The checker never sorts either tree. -/
theorem Certificate.sorted (v : Certificate file limits side) :
    v.binding.tuples? = some (v.binding.sortedProjection v.rows) :=
  (v.binding.sorted_of_unique_iff _ v.projected v.keys.2).mp ⟨v.corresponds, v.ordered⟩

theorem Certificate.strict (v : Certificate file limits side) :
    ∃ keys, v.binding.orderKeys? = some keys ∧ keys.Pairwise (· < ·) :=
  v.binding.ordered_iff.mp v.ordered

theorem Certificate.roots (v : Certificate file limits side) :
    v.binding.owner.primary.root.toInt = side.primary ∧
    v.binding.secondary.root.toInt = side.primary + 1 := by
  have p := v.binding.owner.primary.rooted
  have q := v.binding.secondary.rooted
  obtain ⟨_, _, _, _, _, _, a, b⟩ := v.profile; omega

theorem Certificate.allocation (v : Certificate file limits .source) :
    let h := WholePlan.targetHeader v.db .incremental v.db.image.header.pageSize
    h.largestRoot = 4 ∧ pageAddress h 2 = 3 ∧ pageAddress h 3 = 4 :=
  Proofs.Formats.Sqlite.Vacuum.TwoRoot.plan v

theorem Certificate.mapped (v : Certificate file limits .target) :
    Integrity.PointerMap.Agrees v.db.image v.snapshot.claims
      (Integrity.WholeImage.edgesOf v.snapshot.forest.trees) := by
  apply v.snapshot.mapped
  have h := v.profile.2.2.1
  cases e : v.snapshot.free.image.header.autoVacuum <;> simp [WholePlan.modeOf, Side.mode, e] at *

theorem Certificate.rootEntries (v : Certificate file limits .target) :
    v.db.image.header.largestRoot = 4 ∧
    File.pointerEntry? v.db.image v.binding.owner.primary.tree.assembly.root = some ⟨.root, 0⟩ ∧
    File.pointerEntry? v.db.image v.binding.secondary.tree.assembly.root = some ⟨.root, 0⟩ :=
  ⟨Proofs.Formats.Sqlite.Vacuum.TwoRoot.largest v v.mapped.autoVacuum,
   Proofs.Formats.Sqlite.Vacuum.TwoRoot.entry _ v.mapped.autoVacuum,
   Proofs.Formats.Sqlite.Vacuum.TwoRoot.entry _ v.mapped.autoVacuum⟩

private theorem decoded (v : Certificate file limits side) :
    v.binding.secondary.tree.assembly.entries.mapM Schema.ClusteredSecondary.decodeTuple? =
      v.binding.tuples? := by
  rw [v.sorted, List.mapM_eq_some_iff_forall₂]
  exact List.Forall₂.imp (fun e xs h => ((v.binding.tuple_iff e xs).mp h).1)
    ((v.binding.tuples_iff _).mp v.sorted)

theorem Replay.tuples {before : Certificate file limits .source} {into? : Option String}
    (r : Replay before output into?) : r.after.binding.tuples? = before.binding.tuples? := by
  rw [← decoded r.after, ← decoded before, r.secondary]

end Silmaril.Formats.Sqlite.Vacuum.TwoRoot
