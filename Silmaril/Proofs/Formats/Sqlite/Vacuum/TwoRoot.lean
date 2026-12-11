module

public import Silmaril.Formats.Sqlite.Vacuum.TwoRoot.Defs
import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Thms
import Silmaril.Formats.Sqlite.Integrity.Ownership.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Vacuum.TwoRoot

open Silmaril.Formats Silmaril.Formats.Sqlite
open Vacuum.TwoRoot Integrity
open Schema.ClusteredSecondary (TreeAt)
variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : WholeImage.Snapshot file limits}

private theorem root {image : File.Image} (t : WholeImage.ReadTree image limits) :
    t.assembly.treeClaim.root = t.assembly.root := by
  have h := t.layout
  simp only [WholeImage.layoutOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

private theorem claimed (t : TreeAt s) (p : Nat)
    (hp : p ∈ t.tree.assembly.root :: t.tree.assembly.treeClaim.pages) :
    (⟨p, .tree t.tree.assembly.root⟩ : Ownership.Claim) ∈ s.claims.entries := by
  have ht : t.tree.assembly ∈ s.forest.trees :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, t.present, rfl⟩)
  have hc : t.tree.assembly.treeClaim ∈ s.claims.trees := List.mem_map.mpr ⟨_, ht, rfl⟩
  unfold Ownership.Claims.entries
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨_, hc, by rw [root]; exact List.mem_map.mpr ⟨p, hp, rfl⟩⟩

theorem disjoint {side : Side} (v : Certificate file limits side) :
    let a := v.binding.owner.primary.tree.assembly
    let j := v.binding.secondary.tree.assembly
    ∀ p ∈ a.root :: a.treeClaim.pages, p ∉ j.root :: j.treeClaim.pages := by
  intro a j p hp hj
  have h := v.snapshot.owned.owner_unique (claimed v.binding.owner.primary p hp)
    (claimed v.binding.secondary p hj) rfl
  exact v.binding.separate (Ownership.Role.tree.inj (congrArg Ownership.Claim.role h))

theorem entry (t : TreeAt s) (ha : s.free.image.header.autoVacuum = true) :
    File.pointerEntry? s.free.image t.tree.assembly.root = some ⟨.root, 0⟩ := by
  have hr := s.forest.roots (t.cell, t.tree) t.present
  obtain ⟨n, hn, _, hm⟩ := s.catalog_root_mapped ha s.forest.complete
    (cell := t.cell) (List.mem_map.mpr ⟨_, t.present, rfl⟩)
  exact Option.some.inj (hn.symm.trans hr) ▸ hm

theorem largest (v : Certificate file limits .target) (ha : v.db.image.header.autoVacuum = true) :
    v.db.image.header.largestRoot = 4 := by
  change v.snapshot.free.image.header.largestRoot = 4
  rw [← (v.snapshot.mapped ha).largest]
  obtain ⟨_, _, _, _, _, _, hp, hj⟩ := v.profile
  simp [PointerMap.largestRoot, WholeImage.Snapshot.claims, Freelist.Evidence.claimsWith,
    WholeImage.Forest.trees, v.binding.objects, root, v.snapshot.forest.schemaRoot, hp, hj, Side.primary]

theorem plan (v : Certificate file limits .source) :
    let h := Vacuum.WholePlan.targetHeader v.db .incremental v.db.image.header.pageSize
    h.largestRoot = 4 ∧ Vacuum.pageAddress h 2 = 3 ∧ Vacuum.pageAddress h 3 = 4 := by
  have hs : v.db.image.header.pageSize = 1024 := v.profile.1
  have hz : v.db.image.header.reserved = 0 := v.profile.2.1
  have hc : v.db.objects.countP (fun o => o.tree?.isSome) = 2 := rfl
  simp [Vacuum.WholePlan.targetHeader, hc, Vacuum.pageAddress, File.Header.autoVacuum,
    File.Header.usableSize, File.Header.lockPage, hs, hz]

end Silmaril.Proofs.Formats.Sqlite.Vacuum.TwoRoot
