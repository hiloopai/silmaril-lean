module
public import Silmaril.Formats.Sqlite.Integrity.TreeOrder.Defs
public import Silmaril.Formats.Sqlite.Integrity.LeafOrder.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.TreeOrder
open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.TreeOrder
open BTree.Wire.Tree (Assembly Limits PhysicalTree PageEvidence CellEvidence)
open LeafOrder (Batch Inversion)
open OwnerReport (Groups)
variable {file : Bytes} {k : Nat} {l : Limits}

theorem branch_layout {image : File.Image} {a : Assembly}
    (h : branched image a = true) (ht : a.family = .table) :
    WholeImage.layoutOk image a = WholeImage.rowidOrder a.entries := by
  simp only [branched, Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨_, hr, _, hd, hp, hn⟩ := h
  have hgt : (WholeImage.height? Tree.maxLevels a.tree).isSome = true := by
    cases h : WholeImage.height? Tree.maxLevels a.tree <;> simp_all
  have hc : a.tree.pagesEvidence.all (WholeImage.pageCovered image a.root) = true := by
    apply List.all_eq_true.mpr
    intro p h
    have ok := List.all_eq_true.mp hp p h
    simp only [TreeOrder.pageOk, Bool.and_eq_true] at ok
    exact ok.1.1.2
  simp [WholeImage.layoutOk, ht, hr, hgt, hc, hn]

theorem scope (x : Observation file k l) :
    let f := x.prepared.evidence
    x.tree.family = .table ∧ branched f.free.image x.tree = true ∧
      ∀ i, (f.tree i).root ≠ x.tree.root → LeafOrder.plain f.free.image (f.tree i) = true := by
  let f := x.prepared.evidence
  let b := Fin.mk k x.prepared.bound
  have h := f.layouts b
  change LeafOrder.accepts _ (x.prepared.catalog.get b).root _ _ shape = true at h
  simp only [LeafOrder.accepts, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', (LeafOrder.bindings f b).1, ↓reduceIte] at h
  dsimp only
  refine ⟨h.2.1, ?_, ?_⟩
  · change branched f.free.image (f.tree b) = true
    simpa [shape, h.2.1, h.2.2] using h.1.2
  · intro i hi
    have ok := (LeafOrder.layout f i).mpr hi
    have hs := (LeafOrder.bindings f i).2.2
    unfold shape at hs
    split at hs
    · rename_i e
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at e
      rw [branch_layout hs e.1, e.2] at ok
      contradiction
    · exact hs

theorem leaf_visit (p : PageEvidence) (vs : List Visit) (h : route? (.leaf p) = some vs) :
    ∃ b, vs = [.leaf b] ∧ b.page = p.number ∧ b.ids.Nodup ∧
      List.Forall₂ (fun c x => c.rowid? = some x) p.cells b.ids := by
  simp [route?, Option.bind_eq_some_iff, guard] at h
  obtain ⟨_, xs, he, hw⟩ := h
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp [Option.bind_eq_some_iff] at hw
    exact ⟨⟨p.number, x, xs⟩, hw.2.symm, rfl, List.nodup_cons.mpr hw.1, List.mapM_eq_some_iff_forall₂.mp he⟩

theorem child_schedule (root page right : Nat) (t : PhysicalTree) (ts : List PhysicalTree)
    (c : CellEvidence) (cs : List CellEvidence) (vs : List Visit)
    (h : between? page right (t :: ts) (c :: cs) = some vs) :
    ∃ key left rest, c.leftChild? = some t.number ∧ c.rowid? = some key ∧
      route? t = some left ∧ between? page right ts cs = some rest ∧
      vs = left ++ .separator page c.index key :: rest ∧
      schedule root vs = schedule root rest ++ schedule root left := by
  simp [between?, guard, Option.bind_eq_some_iff] at h
  obtain ⟨hc, key, hk, left, hl, rest, hr, rfl⟩ := h
  exact ⟨key, left, rest, hc, hk, hl, hr, rfl, by simp [schedule, Visit.issues]⟩

theorem local_sites (b : Run) (root : Nat) (i : Inversion) :
    i ∈ b.issues root ↔ ∃ j < b.ids.length - 1, ∃ x y,
      b.ids[j]? = some x ∧ b.ids[j + 1]? = some y ∧ x.toInt ≥ y.toInt ∧ i = ⟨root, j, x, b.page⟩ := by
  simp only [Run.issues, List.mem_map, LeafOrder.sites]
  constructor
  · rintro ⟨_, ⟨j, hj, x, y, hx, hy, h, rfl⟩, rfl⟩
    exact ⟨j, hj, x, y, by simpa using hx, by simpa using hy, h, rfl⟩
  · rintro ⟨j, hj, x, y, hx, hy, h, rfl⟩
    exact ⟨⟨root, j, x, root⟩, ⟨j, hj, x, y, by simpa using hx, by simpa using hy, h, rfl⟩, rfl⟩

theorem boundary_schedule (root : Nat) (lo : Int) (vs : List Visit) (h : ranges lo vs = true) :
    ∃ first, lo < first ∧ boundaries? root vs = some (first, schedule root vs) := by
  induction lo, vs using ranges.induct with
  | case1 lo b =>
    have hb : b.Within lo Tree.largestInt64 := by simpa [ranges] using h
    have hf := hb b.first (by simp [Run.ids])
    have hl := hb b.last (List.getLast_mem ..)
    exact ⟨_, hf.1, by simp [boundaries?, schedule, hl.2, Visit.issues]⟩
  | case2 lo b p j key rest ih =>
    simp only [ranges, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨first, lt, eq⟩ := ih h.2
    have hf := h.1 b.first (by simp [Run.ids])
    have hl := h.1 b.last (List.getLast_mem ..)
    exact ⟨_, hf.1, by simp [boundaries?, eq, lt, hl.2, schedule, Visit.issues]⟩
  | case3 => simp [ranges] at h

private theorem step_of_lt {x y : Tree.Entry} (h : x.key < y.key) : x.Step y := by
  cases x <;> cases y <;> simp_all [Tree.Entry.Step, Tree.Entry.key]
  omega

private theorem cross {lo : Int} {vs : List Visit} (h : ranges lo vs = true) :
    (∀ v ∈ vs, ∀ x ∈ v.keys, lo < x.key) ∧
    vs.Pairwise (fun v w => ∀ x ∈ v.keys, ∀ y ∈ w.keys, x.Step y) := by
  induction lo, vs using ranges.induct with
  | case1 lo b =>
    have hb : b.Within lo Tree.largestInt64 := by simpa [ranges] using h
    refine ⟨?_, by simp⟩
    intro v hv x hx
    cases List.mem_singleton.mp hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact (hb z hz).1
  | case2 lo b p j key rest ih =>
    simp only [ranges, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨lower, sorted⟩ := ih h.2
    have first := h.1 b.first (by simp [Run.ids])
    have lt : lo < key.toInt := lt_of_lt_of_le first.1 first.2
    constructor
    · intro v hv x hx
      simp only [List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        exact (h.1 z hz).1
      · cases List.mem_singleton.mp hx
        exact lt
      · exact lt_trans lt (lower _ hv _ hx)
    · refine .cons ?_ (.cons ?_ sorted)
      · intro w hw x hx y hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        rcases List.mem_cons.mp hw with rfl | hr
        · cases List.mem_singleton.mp hy
          exact (h.1 z hz).2
        · exact step_of_lt (lt_of_le_of_lt (h.1 z hz).2 (lower _ hr _ hy))
      · intro w hw x hx y hy
        cases List.mem_singleton.mp hx
        exact step_of_lt (lower _ hw _ hy)
  | case3 => simp [ranges] at h

theorem separated {a : Assembly} (w : Walk a) :
    w.visits.Pairwise (fun v u => ∀ x ∈ v.keys, ∀ y ∈ u.keys, x.Step y) :=
  (cross w.interval).2

private def rows : Tree.Entry → List (Option Int)
  | .row id => [some id]
  | .separator _ => []

private theorem key_rows (vs : List Visit) :
    (vs.flatMap Visit.keys).flatMap rows = (vs.flatMap Visit.ids).map (fun id => some id.toInt) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases v <;> simp [Visit.keys, Visit.ids, rows, List.flatMap_map, ih]
    exact List.map_eq_flatMap.symm

private theorem decoded_keys {f : BTree.Wire.Tree.Entry → Option (List Cell)}
    {es : List BTree.Wire.Tree.Entry} {gs : List (List Cell)} {ks : List Tree.Entry}
    (hg : es.mapM f = some gs) (hk : es.mapM key? = some ks)
    (he : ∀ e g k, f e = some g → key? e = some k →
      g.map (fun c => c.rowid.map Int64.toInt) = rows k) :
    gs.flatten.map (fun c => c.rowid.map Int64.toInt) = ks.flatMap rows := by
  have hs := List.mapM_eq_some_iff_forall₂.mp hg
  have ht := List.mapM_eq_some_iff_forall₂.mp hk
  clear hg hk
  induction hs generalizing ks with
  | nil => cases ht; rfl
  | cons h hs ih =>
    cases ht with
    | cons k ht => simp [he _ _ _ h k, ih ht]

theorem logical_ids {a : Assembly} (w : Walk a) {cs : List Cell} (hc : WholeImage.tableCells? a = some cs) :
    cs.map (fun c => c.rowid.map Int64.toInt) = (w.visits.flatMap Visit.ids).map (fun id => some id.toInt) := by
  rw [← key_rows]
  simp only [WholeImage.tableCells?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
  obtain ⟨_, _, gs, hg, rfl⟩ := hc
  apply decoded_keys hg w.forward
  intro e g k h hk
  cases e with
  | indexRecord _ => contradiction
  | tableSeparator _ => cases h; cases hk; rfl
  | tableRow id raw =>
    cases hk
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl

end Silmaril.Proofs.Formats.Sqlite.Integrity.TreeOrder
