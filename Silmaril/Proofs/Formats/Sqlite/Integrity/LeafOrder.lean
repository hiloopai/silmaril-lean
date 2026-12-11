module
public import Silmaril.Formats.Sqlite.Integrity.LeafOrder.Defs
public import Silmaril.Formats.Sqlite.Integrity.OwnerReport.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.LeafOrder
open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.LeafOrder
open BTree.Wire.Tree (Limits Assembly)
open OwnerReport (Catalog Selection Slot Plan Groups)
variable {base file : Bytes} {bl l : Limits} {s : WholeImage.Snapshot base bl}
variable {c : Catalog} {bad : Fin c.size} {a : Selection c}

theorem bindings {shape : Shape} (f : Frame c bad file l shape) (i : Fin c.size) :
    (f.tree i).root = (c.get i).root ∧
    (f.tree i).family = (c.get i).family ∧ shape f.free.image (f.tree i) = true := by
  have h := f.layouts i
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem coverage {shape : Shape} (f : Frame c bad file l shape) (a : Selection c) :
    ((a.owners.flatMap OwnerReport.Owner.slots).map f.tree).Perm f.trees ∧
    (1 :: (a.owners.flatMap OwnerReport.Owner.slots).map (fun i => (f.tree i).root)).Nodup := by
  constructor
  · simpa only [Frame.trees, List.ofFn_eq_map] using a.covers.1.map f.tree
  · simpa only [(bindings f _).1] using a.covers.2.1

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

theorem layout {shape : Shape} (f : Frame c bad file l shape) (i : Fin c.size) :
    WholeImage.layoutOk f.free.image (f.tree i) = true ↔ (f.tree i).root ≠ (f.tree bad).root := by
  have h := f.layouts i
  change accepts _ _ _ (f.tree i) shape = true at h
  rw [(bindings f bad).1]
  simp only [accepts, Bool.and_eq_true] at h
  by_cases he : (f.tree i).root = (c.get bad).root
  · simp only [he, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    simp [he, WholeImage.layoutOk, h.2.1, h.2.2]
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
      x.toInt ≥ y.toInt ∧ i = ⟨r, j, x, r⟩ := by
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

theorem selected {shape : Shape} (f : Frame c bad file l shape) {d : Schema.LeafCatalog.Binding}
    {xs : List (OwnerReport.Secondary c)} (hm : ∀ i ∈ xs, i.Matches d) :
    let pairs := xs.map (fun i => (Resolved.indexDef i.decl.binding, f.tree i.pos))
    WholeImage.IndexOrder.select d.row.name pairs = pairs := by
  apply List.filter_eq_self.mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hn := congrArg (fun p => p.1.name) (hm i hi).1
  change i.decl.owner.row.name = d.row.name at hn
  simp [Resolved.indexDef, SameName, hn]

private theorem counts_shared {trees : Fin c.size → Assembly} {o : OwnerReport.Owner c} {g : Groups}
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

theorem project_trace {trees : Fin c.size → Assembly} {os : List (OwnerReport.Owner c)}
    {gs : List Groups} (hp : os.mapM (groups trees) = .ok gs) (p : Profile) :
    Report.project p (OwnerReport.trace gs) =
      gs.flatMap Groups.counts ++ Report.project p (gs.flatMap Groups.rows) := by
  have h := List.mapM_eq_ok_iff_forall₂.mp hp
  have hc : ∀ i ∈ gs.flatMap Groups.counts, i.shared = true := by
    intro i hi
    obtain ⟨g, hg, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hg
    exact counts_shared (h.get (h.length_eq.symm ▸ k.isLt) k.isLt) i hi
  cases p <;> simp [OwnerReport.trace, Report.project, List.filter_eq_self.mpr hc]

/-! Target-only preparation and compatibility. -/

theorem no_snapshot {shape : Shape} (f : Frame c bad file l shape) :
    ¬ Nonempty (WholeImage.Snapshot file l) := by
  rintro ⟨s⟩
  have ef := Except.ok.inj (f.admitted.symm.trans s.admitted)
  have fs := f.schema.read
  have ss := s.forest.schema.read
  rw [f.first] at fs
  rw [s.forest.schemaRoot] at ss
  have ee : f.schema.assembly = s.forest.schema.assembly := by
    simp only [ef] at fs
    exact Except.ok.inj (fs.symm.trans ss)
  have hm : (c.get bad).cell ∈ s.forest.objects.map Prod.fst := by
    have hc := f.catalog
    rw [ee, s.forest.complete] at hc
    rw [Option.some.inj hc]
    exact List.mem_ofFn.mpr ⟨bad, rfl⟩
  obtain ⟨obj, ho, hx⟩ := List.mem_map.mp hm
  obtain ⟨hr, ht⟩ := f.loaded bad
  rw [← hx, s.forest.roots obj ho] at hr
  rw [ef, ← Option.some.inj hr, obj.2.read] at ht
  have h := obj.2.layout
  rw [Except.ok.inj ht, ← ef] at h
  exact (layout f bad).mp h rfl

theorem supplied {k : Nat} {supply : Supply} {x : Observation file k l}
    (h : inspectTarget file k supply l = .ok x) : supply x.catalog = .ok x.roles.owners := by
  unfold inspectTarget at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  next t ht =>
    cases hs : supply t.catalog with
    | error e => simp [hs, Except.mapError] at h
    | ok os =>
      simp only [hs, Except.mapError] at h
      cases ha : OwnerReport.select t.catalog os with
      | error e => simp [ha] at h
      | ok a =>
        simp only [ha] at h
        split at h
        · contradiction
        · cases h
          simpa [(OwnerReport.select_exact os a).mp ha] using hs

theorem catalog_unique {v : Catalog} {j : Fin v.size} (f : Frame c bad file l) (g : Frame v j file l) :
    c = v := by
  have ef := Except.ok.inj (f.admitted.symm.trans g.admitted)
  have fs := f.schema.read
  have gs := g.schema.read
  rw [f.first] at fs
  rw [g.first] at gs
  simp only [ef] at fs
  have ee := Except.ok.inj (fs.symm.trans gs)
  have hc := f.catalog
  rw [ee, g.catalog] at hc
  have he := Option.some.inj hc
  obtain ⟨n, left⟩ := c
  obtain ⟨m, right⟩ := v
  have hl : m = n := by simpa using congrArg List.length he
  subst m
  congr 1
  funext i
  have cellEq : (left i).cell = (right i).cell := congrFun (List.ofFn_inj.mp he.symm) i
  obtain ⟨h1, a1⟩ := f.loaded i
  obtain ⟨h2, a2⟩ := g.loaded i
  dsimp only at h1 h2 a1 a2
  rw [cellEq, h2] at h1
  have rootEq := Option.some.inj h1.symm
  rw [ef, rootEq, a2] at a1
  have familyEq := ((bindings f i).2.1.symm.trans (congrArg Assembly.family (Except.ok.inj a1.symm))).trans
    (bindings g i).2.1
  cases hx : left i
  cases hy : right i
  simp only [hx, hy] at cellEq rootEq familyEq
  grind

private theorem finish_complete (d : Damage a bad file l) (f : Frame c bad file l) :
    ∃ e, finish a f = .ok e ∧ e.batch = d.batch := by
  have ef := Except.ok.inj (f.admitted.symm.trans d.evidence.admitted)
  have eq : f.tree = d.evidence.tree := by
    funext i
    have h := (f.loaded i).2
    rw [ef, (d.evidence.loaded i).2] at h
    exact Except.ok.inj h.symm
  have hi : ids? (f.tree bad) = some d.ids := eq ▸ d.cellOrder
  have hn : inversions (f.tree bad).root d.ids ≠ [] := eq ▸ d.nonempty
  have hp : a.owners.mapM (groups f.tree) = .ok d.logical := eq ▸ d.produced
  refine ⟨⟨f, d.ids, hi, hn, d.logical, hp⟩, ?_, by simp [Damage.batch, eq]⟩
  unfold finish
  dsimp only
  split
  · grind
  next ids h =>
    have e := Option.some.inj (h.symm.trans hi)
    subst ids
    simp only [dite_eq_left hn]
    split
    · grind
    next gs hg =>
      have e := Except.ok.inj (hg.symm.trans hp)
      subst gs
      rfl

private theorem load_self {image : File.Image} (x : Loaded image l) : load image l x.cell = .ok x := by
  unfold load
  split
  · grind [x.rooted]
  next r e =>
    have hr := Option.some.inj (e.symm.trans x.rooted)
    subst r
    split
    · grind [x.read]
    next t ht =>
      have he := Except.ok.inj (ht.symm.trans x.read)
      subst t
      simp

private theorem read_self {image : File.Image} (x : WholeImage.ReadTree image l) :
    WholeImage.readTree image l x.assembly.root = .ok x := by
  unfold WholeImage.readTree
  split
  · grind [x.read]
  next t ht =>
    have he := Except.ok.inj (ht.symm.trans x.read)
    subst t
    simp [x.layout]

private theorem load_all {image : File.Image} (xs : List (Loaded image l)) :
    (xs.map Loaded.cell).mapM (load image l) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, load_self, ih, bind, Except.bind, pure, Except.pure]

theorem prepare_complete (f : Frame c bad file l) :
    ∃ t, prepare file bad.val l = .ok t := by
  let obj : Fin c.size → Loaded f.free.image l := fun i =>
    ⟨(c.get i).cell, f.tree i,
      by rw [(bindings f i).1]; exact (f.loaded i).1,
      by rw [(bindings f i).1]; exact (f.loaded i).2⟩
  let xs := List.ofFn obj
  have hc : WholeImage.tableCells? f.schema.assembly = some (xs.map Loaded.cell) := by
    simp [f.catalog, xs, List.map_ofFn, obj, Function.comp_def]
  have hrd := read_self f.schema
  rw [f.first] at hrd
  unfold prepare prepareWith
  split
  · have := f.rejected; grind
  next root hr =>
    have er := WholeImage.Stop.layout.inj (Except.error.inj (hr.symm.trans f.rejected))
    subst root
    split
    · have := f.admitted; grind
    next free hf =>
      have ef := Except.ok.inj (hf.symm.trans f.admitted)
      subst free
      simp only [hrd, Except.mapError, bind, Except.bind, f.header, f.first, f.simple, and_self, dite_true,
        hc, load_all]
      have hlen : xs.length = c.size := List.length_ofFn
      have hb : bad.val < xs.length := hlen.symm ▸ bad.isLt
      have hx (i : Fin xs.length) : xs.get i = obj (Fin.cast hlen i) := by
        simp [xs]
        rfl
      have br : (xs.get ⟨bad.val, hb⟩).tree.root = (c.get bad).root := by
        rw [hx]
        exact (bindings f bad).1
      have he : some (xs.map Loaded.cell) = some (List.ofFn fun i => (xs.get i).cell) := by
        congr 1
        apply List.ext_getElem <;> simp
      have hl : ∀ i, accepts f.free.image (xs.get ⟨bad.val, hb⟩).tree.root
          ⟨(xs.get i).cell, (xs.get i).tree.root, (xs.get i).tree.family⟩ (xs.get i).tree = true := by
        intro i
        rw [br, hx]
        dsimp only [obj]
        rw [(bindings f _).1, (bindings f _).2.1]
        exact f.layouts _
      have heq : (List.ofFn fun i => (xs.get i).tree) = List.ofFn f.tree := by
        apply List.ext_getElem <;> simp [xs, obj]
      simp only [dite_eq_left hb, dite_eq_left br, dite_eq_left he, dite_eq_left hl]
      split
      next e eq => rw [heq, f.owned] at eq; contradiction
      · exact ⟨_, rfl⟩
  · have := f.rejected; grind

theorem overlap (a : Plan s) (i : Slot s) (supply : Supply)
    (hs : supply (OwnerReport.catalogOf s) = .ok a.owners)
    (hc : ∀ t, prepare file i.val l = .ok t → t.catalog = OwnerReport.catalogOf s) :
    (inspectTarget file i.val supply l).map Observation.batch =
      (inspect a i file l).map Damage.batch := by
  unfold inspect frame inspectTarget
  cases hp : prepare file i.val l with
  | error e => rfl
  | ok t =>
    rcases t with ⟨v, hb, f⟩
    have he : v = OwnerReport.catalogOf s := hc _ hp
    subst v
    have sel : OwnerReport.select _ a.owners = .ok a.selection := OwnerReport.select_self a.selection
    simp only [hs, Except.mapError, sel, bind, Except.bind, pure, Except.pure, dite_true]
    change _ = (finish a.selection f).map Damage.batch
    cases finish a.selection f <;> rfl

theorem from_witness (d : Damage a bad file l) (supply : Supply)
    (hs : supply c = .ok a.owners) :
    ∃ x, inspectTarget file bad.val supply l = .ok x ∧ x.batch = d.batch := by
  obtain ⟨t, ht⟩ := prepare_complete d.evidence
  rcases t with ⟨v, hb, f⟩
  have h := catalog_unique f d.evidence
  subst v
  obtain ⟨e, he, hb⟩ := finish_complete d f
  simp only [inspectTarget, ht, hs, Except.mapError, OwnerReport.select_self, he, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl, hb⟩

end Silmaril.Proofs.Formats.Sqlite.Integrity.LeafOrder
