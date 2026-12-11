module
public import Silmaril.Formats.Sqlite.Integrity.LeafOrder.Defs
public import Silmaril.Formats.Sqlite.Integrity.OwnerReport.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.LeafOrder
open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.LeafOrder
open BTree.Wire.Tree (Limits Assembly)
open OwnerReport (Slot Plan Groups)
variable {base file : Bytes} {bl l : Limits} {s : WholeImage.Snapshot base bl} {bad : Slot s} {a : Plan s}

theorem bindings (f : Frame s bad file l) (i : Slot s) :
    (f.tree i).root = (OwnerReport.tree s i).root ∧
    (f.tree i).family = (OwnerReport.tree s i).family ∧ plain f.free.image (f.tree i) = true := by
  have h := f.layouts i
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem coverage (f : Frame s bad file l) (a : Plan s) :
    ((a.owners.flatMap OwnerReport.Owner.slots).map f.tree).Perm f.trees ∧
    (1 :: (a.owners.flatMap OwnerReport.Owner.slots).map (fun i => (f.tree i).root)).Nodup := by
  have he : (List.finRange s.forest.objects.length).map f.tree = f.trees := by
    apply List.ext_getElem
    · simp [f.size]
    · intro n hn hm
      simp [Frame.tree]
  exact ⟨he ▸ a.covers.1.map f.tree, by simpa only [(bindings f _).1] using a.disjoint⟩

theorem plain_layout {image : File.Image} {t : Assembly} (h : plain image t = true)
    (hf : t.family = .table) : WholeImage.layoutOk image t = WholeImage.rowidOrder t.entries := by
  unfold plain at h
  split at h
  · contradiction
  next p eq =>
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
    obtain ⟨_, _, _, root, _, _, _, covered, count, _⟩ := h
    simp [WholeImage.layoutOk, eq, hf, BTree.Wire.Tree.PhysicalTree.pagesEvidence,
      WholeImage.height?, Tree.maxLevels, root, covered, count]

theorem layout (f : Frame s bad file l) (i : Slot s) :
    WholeImage.layoutOk f.free.image (f.tree i) = true ↔ (f.tree i).root ≠ (f.tree bad).root := by
  have h := f.layouts i
  change accepts _ _ _ (f.tree i) = true at h
  rw [(bindings f bad).1]
  simp only [accepts, Bool.and_eq_true] at h
  by_cases he : (f.tree i).root = (OwnerReport.tree s bad).root
  · simp only [he, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    simp [he, plain_layout (bindings f i).2.2 h.2.1, h.2.2]
  · simp only [beq_iff_eq, he, ↓reduceIte] at h
    simp [he, h.2]

theorem cells (d : Damage a bad file l) :
    ∃ p, (d.evidence.tree bad).tree = .leaf p ∧ p.kind = .tableLeaf ∧
      List.Forall₂ (fun c id => c.rowid? = some id) p.cells d.ids.toList ∧ d.ids.toList.Nodup := by
  have h := d.cellOrder
  unfold ids? at h
  split at h
  next p eq =>
    simp [Option.bind_eq_some_iff, guard] at h
    obtain ⟨hk, ids, hi, hu, he⟩ := h
    rw [← he]
    exact ⟨p, eq, hk, List.mapM_eq_some_iff_forall₂.mp hi, hu⟩
  · contradiction

private theorem entry_ids {cs : List BTree.Wire.Tree.CellEvidence} {ids : List Int64}
    (h : List.Forall₂ (fun c x => c.rowid? = some x) cs ids)
    (hk : ∀ c ∈ cs, c.kind = .tableLeaf)
    (hl : (cs.filterMap BTree.Wire.Tree.cellEntry?).length = cs.length) :
    List.Forall₂ (fun e x => ∃ raw, e = .tableRow x raw) (cs.filterMap BTree.Wire.Tree.cellEntry?) ids := by
  induction h with
  | nil => exact .nil
  | @cons c x cs xs hx hs ih =>
    have hc := hk c (by simp)
    have hb := List.length_filterMap_le BTree.Wire.Tree.cellEntry? cs
    cases hp : c.payload? <;>
      simp only [List.filterMap_cons, BTree.Wire.Tree.cellEntry?, hc, hx, hp, List.length_cons] at hl ⊢
    · omega
    · exact .cons ⟨_, rfl⟩ (ih (fun c h => hk c (List.mem_cons_of_mem _ h)) (by omega))

theorem entries (d : Damage a bad file l) :
    List.Forall₂ (fun e x => ∃ raw, e = .tableRow x raw) (d.evidence.tree bad).entries d.ids.toList := by
  obtain ⟨p, he, hk, ids, _⟩ := cells d
  have hp := (bindings d.evidence bad).2.2
  simp only [plain, he, Bool.and_eq_true, beq_iff_eq] at hp
  have hl := hp.1.1.2.trans hp.1.2.symm
  simp only [Assembly.entries, he, BTree.Wire.Tree.PhysicalTree.entries] at hl ⊢
  apply entry_ids ids _ hl
  intro c hc
  have hm : c ∈ p.cells.zipIdx.map Prod.fst := by simpa using hc
  obtain ⟨⟨_, j⟩, hj, rfl⟩ := List.mem_map.mp hm
  have ht := List.all_eq_true.mp hp.2 _ hj
  simp only [Bool.and_eq_true, beq_iff_eq, hk] at ht
  exact ht.1.2

theorem atCell_iff (r : Nat) (ids : Array Int64) (j : Nat) (i : Inversion) :
    atCell r ids j = some i ↔ ∃ x y, ids[j]? = some x ∧ ids[j + 1]? = some y ∧
      x.toInt ≥ y.toInt ∧ i = ⟨r, j, x⟩ := by
  simp [atCell, Option.bind_eq_some_iff, guard]
  grind

theorem right_to_left (r : Nat) (ids : Array Int64) :
    (inversions r ids).Pairwise (fun x y => y.cell < x.cell) := by
  apply List.Pairwise.filterMap (R := fun j k => k < j) _ _ (List.pairwise_reverse.mpr List.pairwise_lt_range)
  intro j k h x hx y hy
  obtain ⟨_, _, _, _, _, rfl⟩ := (atCell_iff ..).mp hx
  obtain ⟨_, _, _, _, _, rfl⟩ := (atCell_iff ..).mp hy
  exact h

theorem produced (d : Damage a bad file l) :
    List.Forall₂ (fun o g => groups d.evidence.tree o = .ok g) a.owners d.logical :=
  List.mapM_eq_ok_iff_forall₂.mp d.produced

theorem selected (f : Frame s bad file l) {d : Schema.LeafCatalog.Binding}
    {xs : List (OwnerReport.Secondary s)} (hm : ∀ i ∈ xs, i.Matches d) :
    let pairs := xs.map (fun i => (Resolved.indexDef i.decl.binding, f.tree i.pos))
    WholeImage.IndexOrder.select d.row.name pairs = pairs := by
  apply List.filter_eq_self.mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have h := List.filter_eq_self.mp (OwnerReport.selected hm) i.pair (List.mem_map.mpr ⟨i, hi, rfl⟩)
  exact h

private theorem counts_shared {trees : Slot s → Assembly} {o : OwnerReport.Owner s} {g : Groups}
    (h : groups trees o = .ok g) : ∀ i ∈ g.counts, i.shared = true := by
  unfold groups at h
  split at h
  · obtain ⟨ts, _, rfl⟩ := (OwnerReport.primary_result ..).mp h
    simp
  · dsimp only at h
    split at h
    · contradiction
    rw [(OwnerReport.rowid_result h).1]
    intro i hi
    obtain ⟨idx, _, hi⟩ := List.mem_filterMap.mp hi
    split at hi <;> cases hi
    rfl

theorem phases (d : Damage a bad file l) (p : Profile) :
    Report.project p d.batch.logical =
      d.logical.flatMap Groups.counts ++ Report.project p (d.logical.flatMap Groups.rows) := by
  have h := produced d
  have hc : ∀ i ∈ d.logical.flatMap Groups.counts, i.shared = true := by
    intro i hi
    obtain ⟨g, hg, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hg
    exact counts_shared (h.get (h.length_eq.symm ▸ k.isLt) k.isLt) i hi
  cases p <;> simp [Damage.batch, OwnerReport.trace, Report.project, List.filter_eq_self.mpr hc]

end Silmaril.Proofs.Formats.Sqlite.Integrity.LeafOrder
