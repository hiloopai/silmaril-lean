module

public import Silmaril.Formats.Sqlite.Vacuum.Clustered.Defs
import Silmaril.Formats.Sqlite.Schema.Clustered.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Vacuum.Clustered

open Silmaril.Formats.Sqlite
open BTree.Wire.Tree
open Vacuum.Clustered

private def slots (t : PhysicalTree) : List (Option Entry) :=
  t.pagesEvidence.flatMap fun p => p.cells.map cellEntry?

private theorem cell (c : CellEvidence) :
    ((cellEntry? c).toList.map some).Subperm [cellEntry? c] := by
  cases cellEntry? c <;> simp

private theorem leaf (cs : List CellEvidence) :
    ((cs.filterMap cellEntry?).map some).Subperm (cs.map cellEntry?) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    cases h : cellEntry? c <;> simpa [h] using (cell c).append ih

private theorem interleave (ts : List PhysicalTree) (cs : List CellEvidence)
    (ih : ∀ t ∈ ts, (t.entries.map some).Subperm (slots t)) :
    ((interleaveEntries ts cs).map some).Subperm (cs.map cellEntry? ++ ts.flatMap slots) := by
  induction ts generalizing cs with
  | nil => simp [interleaveEntries]
  | cons t ts rec =>
    have ht := ih t (by simp)
    have hr := rec (ih := fun u hu => ih u (by simp [hu]))
    cases cs with
    | nil => simpa [interleaveEntries] using ht.append (hr [])
    | cons c cs =>
      have h := ht.append ((cell c).append (hr cs))
      have swap := (List.perm_append_comm (l₁ := slots t)
        (l₂ := cellEntry? c :: cs.map cellEntry?)).append_right (ts.flatMap slots)
      simp only [List.append_assoc, List.cons_append] at swap h
      simpa [interleaveEntries] using h.trans swap.subperm

/-- Interleaving can only consume exposed slots, once per occurrence.
Even malformed shapes or missing payloads cannot add records. -/
private theorem traversal (t : PhysicalTree) :
    (t.entries.map some).Subperm (slots t) := by
  induction t using PhysicalTree.rec (motive_2 := fun ts =>
      ∀ u ∈ ts, (u.entries.map some).Subperm (slots u)) with
  | leaf p => simpa [slots, PhysicalTree.pagesEvidence, PhysicalTree.entries] using leaf p.cells
  | node p ts ih =>
    simp only [PhysicalTree.entries, slots, PhysicalTree.pagesEvidence, List.flatMap_cons, ← List.flatMap_def,
      List.flatMap_assoc]
    exact interleave ts p.cells ih
  | nil u hu => cases hu
  | cons t ts ht hs u hu =>
    rcases List.mem_cons.mp hu with rfl | h
    · exact ht
    · exact hs u h

variable {file : Silmaril.Formats.Bytes} {limits : Limits}

private theorem height_bound {k h : Nat} {t : PhysicalTree}
    (hx : Integrity.WholeImage.height? k t = some h) : 0 < h ∧ h ≤ k := by
  induction k generalizing h t with
  | zero => simp [Integrity.WholeImage.height?] at hx
  | succ k ih =>
    cases t with
    | leaf p => simp [Integrity.WholeImage.height?] at hx; omega
    | node p cs =>
      cases cs with
      | nil => simp [Integrity.WholeImage.height?] at hx
      | cons c ts =>
        simp [Integrity.WholeImage.height?, List.mapM_cons, Option.bind_eq_some_iff] at hx
        obtain ⟨a, hc, _, _, _, rfl⟩ := hx
        exact ⟨Nat.zero_lt_succ _, Nat.succ_le_succ (ih hc).2⟩

theorem height (v : Verified file limits) :
    ∃ h, Integrity.WholeImage.height? Integrity.Tree.maxLevels v.binding.tree.assembly.tree = some h ∧
      0 < h ∧ h ≤ Integrity.Tree.maxLevels := by
  have h := v.binding.tree.layout
  simp only [Integrity.WholeImage.layoutOk, Bool.and_eq_true] at h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.1.1.1.2
  exact ⟨k, hk, height_bound hk⟩

theorem completeTree {image : File.Image} (t : Integrity.WholeImage.ReadTree image limits)
    (hc : HeightRule.validated.accepts t.assembly.tree) :
    (t.assembly.entries.map some).Perm
      (t.assembly.tree.pagesEvidence.flatMap fun p => p.cells.map cellEntry?) := by
  have h := t.layout
  simp only [Integrity.WholeImage.layoutOk, Bool.and_eq_true, beq_iff_eq] at h
  have hs : t.assembly.tree.pagesEvidence.map (·.cells.length) =
      t.assembly.tree.pagesEvidence.map (·.header.cellCount) := List.map_congr_left hc
  apply (traversal _).perm_of_length_le
  simp only [slots, List.length_flatMap, List.length_map, hs]
  exact h.1.2.ge

theorem legal {h : File.Header} {size : Nat}
    (hg : Vacuum.Options.geometry {} h = .ok (size, 0)) : File.validPageSize h.pageSize = true := by
  cases hv : File.validPageSize h.pageSize with
  | true => rfl
  | false => simp [Vacuum.Options.geometry, Vacuum.require, hv] at hg

private theorem address (h : File.Header) (av : h.autoVacuum = true)
    (hs : File.validPageSize h.pageSize = true) : Vacuum.pageAddress h 2 = 3 := by
  have bound : 0 < h.pageSize ∧ h.pageSize ≤ 65536 := by
    simp [File.validPageSize] at hs
    omega
  have lock : 3 < h.lockPage := by
    have : 3 ≤ 0x40000000 / h.pageSize := (Nat.le_div_iff_mul_le bound.1).mpr (by omega)
    unfold File.Header.lockPage
    omega
  simp [Vacuum.pageAddress, av, lock]

theorem allocation (v : Verified file limits) (hs : File.validPageSize v.db.image.header.pageSize = true) :
    let h := Vacuum.WholePlan.targetHeader v.db .incremental v.db.image.header.pageSize
    h.largestRoot = 3 ∧ Vacuum.pageAddress h 2 = 3 := by
  let h := Vacuum.WholePlan.targetHeader v.db .incremental v.db.image.header.pageSize
  let m := { v.db.image.header with largestRoot := 1, incrementalVacuum := true }
  have hl : h.largestRoot = 3 := by
    change Vacuum.pageAddress m 2 = 3
    exact address m rfl hs
  exact ⟨hl, address h (by simp [File.Header.autoVacuum, hl]) hs⟩

private theorem claim {image : File.Image} (t : Integrity.WholeImage.ReadTree image limits) :
    t.assembly.treeClaim.root = t.assembly.root := by
  have h := t.layout
  simp only [Integrity.WholeImage.layoutOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem mapped_root (v : Verified file limits)
    (ha : v.snapshot.free.image.header.autoVacuum = true) :
    v.snapshot.free.image.header.largestRoot = v.binding.tree.assembly.root ∧
    File.pointerEntry? v.snapshot.free.image v.binding.tree.assembly.root = some ⟨.root, 0⟩ := by
  have hr := v.snapshot.forest.roots (v.binding.cell, v.binding.tree) (by simp [v.binding.sole])
  obtain ⟨n, hn, hgt, he⟩ := v.snapshot.catalog_root_mapped ha v.binding.catalog.1
    (cell := v.binding.cell) (by simp)
  have eq : n = v.binding.tree.assembly.root := Option.some.inj (hn.symm.trans hr)
  subst n
  refine ⟨?_, he⟩
  rw [← (v.snapshot.mapped ha).largest]
  simp [Integrity.PointerMap.largestRoot, Integrity.WholeImage.Snapshot.claims,
    Integrity.Freelist.Evidence.claimsWith, Integrity.WholeImage.Forest.trees, v.binding.sole,
    claim, v.snapshot.forest.schemaRoot, max_eq_right hgt.le]

theorem root_owned (v : Verified file limits) :
    let r := v.binding.root.toInt.toNat
    let f := Integrity.Ownership.Frame.ofImage v.db.image
    1 < r ∧ f.InBounds r ∧ ¬ f.Reserved r ∧
      ⟨r, .tree r⟩ ∈ v.snapshot.claims.entries := by
  let r := v.binding.root.toInt.toNat
  let tree := v.binding.tree.assembly.treeClaim
  have hr : tree.root = r := (claim v.binding.tree).trans v.binding.rooted.2
  have ht : tree ∈ v.snapshot.claims.trees := by
    simp [tree, Integrity.WholeImage.Snapshot.claims, Integrity.Freelist.Evidence.claimsWith,
      Integrity.WholeImage.Forest.trees, v.binding.sole]
  have hm : (⟨r, .tree r⟩ : Integrity.Ownership.Claim) ∈ v.snapshot.claims.entries := by
    unfold Integrity.Ownership.Claims.entries
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨tree, ht, by simp [hr]⟩
  have hp : r ∈ v.snapshot.claims.pages := List.mem_map.mpr ⟨_, hm, rfl⟩
  have h := v.binding.rooted.1
  exact ⟨by omega, v.snapshot.owned.inBounds _ hp, v.snapshot.owned.unreserved _ hp, hm⟩

theorem changed {before : Verified file limits} {output : Silmaril.Formats.Bytes}
    {into? : Option String} {size : Nat} (c : Replay before output into? .validated size .twoToOne) :
    c.after.db.observation ≠ before.db.observation := by
  intro eq
  have keys := congrArg (fun o : Vacuum.Observation => o.objects.map (·.rowid)) eq
  change [c.after.raw.1] = [before.raw.1] at keys
  rw [c.fresh.2.2.2.1, c.old.2.2.2.1] at keys
  contradiction

end Silmaril.Proofs.Formats.Sqlite.Vacuum.Clustered
