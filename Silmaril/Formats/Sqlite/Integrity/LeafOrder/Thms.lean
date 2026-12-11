module
public import Silmaril.Formats.Sqlite.Integrity.LeafOrder.Defs
public import Silmaril.Formats.Sqlite.Integrity.OwnerReport.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.LeafOrder

public section
namespace Silmaril.Formats.Sqlite.Integrity.LeafOrder
open BTree.Wire.Tree (Limits Assembly)
open OwnerReport (Catalog Selection Slot Plan Groups)
variable {base file : Bytes} {bl l : Limits} {s : WholeImage.Snapshot base bl}
variable {c : Catalog} {bad : Fin c.size} {a : Selection c}

/-- The target assembly has the catalog site's root and storage family. -/
theorem bindings {shape : Shape} (f : Frame c bad file l shape) (i : Fin c.size) :
    (f.tree i).root = (c.get i).root ∧
    (f.tree i).family = (c.get i).family ∧ shape f.free.image (f.tree i) = true :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.bindings f i

/-- Combine with Frame.admitted and Frame.catalog for same-byte provenance. -/
theorem slot_read {shape : Shape} (f : Frame c bad file l shape) (i : Fin c.size) :
    WholeImage.rootOf? (c.get i).cell = some (f.tree i).root ∧
    BTree.Wire.Tree.assembleImage f.free.image (f.tree i).root l = .ok (f.tree i) := by
  rw [(bindings f i).1]
  exact f.loaded i

/-- The supplied schedule covers target trees exactly, including all indexes. -/
theorem coverage {shape : Shape} (f : Frame c bad file l shape) (a : Selection c) :
    ((a.owners.flatMap OwnerReport.Owner.slots).map f.tree).Perm f.trees ∧
    (1 :: (a.owners.flatMap OwnerReport.Owner.slots).map (fun i => (f.tree i).root)).Nodup :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.coverage f a

/-- The only unchecked layout obligation on a plain table leaf is order. -/
theorem plain_layout {image : File.Image} {t : Assembly} (h : plain image t = true)
    (hf : t.family = .table) : WholeImage.layoutOk image t = WholeImage.rowidOrder t.entries :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.plain_layout h hf

theorem layout {shape : Shape} (f : Frame c bad file l shape) (i : Fin c.size) :
    WholeImage.layoutOk f.free.image (f.tree i) = true ↔ (f.tree i).root ≠ (f.tree bad).root :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.layout f i

/-- A diagnostic witness entails a strict rejection of those very bytes. -/
theorem rejected (d : Damage a bad file l) :
    WholeImage.read file l = .error (.layout (d.evidence.tree bad).root) := by
  rw [(bindings d.evidence bad).1]
  exact d.evidence.rejected

theorem cells (d : Damage a bad file l) :
    ∃ p, (d.evidence.tree bad).tree = .leaf p ∧ p.kind = .tableLeaf ∧
      List.Forall₂ (fun c id => c.rowid? = some id) p.cells d.ids.toList ∧ d.ids.toList.Nodup :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.cells d

/-- The logical producer reads the same rowids in forward cell order. -/
theorem entries (d : Damage a bad file l) :
    List.Forall₂ (fun e x => ∃ raw, e = .tableRow x raw) (d.evidence.tree bad).entries d.ids.toList :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.entries d

theorem atCell_iff (r : Nat) (ids : Array Int64) (j : Nat) (i : Inversion) :
    atCell r ids j = some i ↔ ∃ x y, ids[j]? = some x ∧ ids[j + 1]? = some y ∧
      x.toInt ≥ y.toInt ∧ i = ⟨r, j, x, r⟩ :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.atCell_iff r ids j i

theorem sites (r : Nat) (ids : Array Int64) (i : Inversion) :
    i ∈ inversions r ids ↔ ∃ j < ids.size - 1, ∃ x y, ids[j]? = some x ∧ ids[j + 1]? = some y ∧
      x.toInt ≥ y.toInt ∧ i = ⟨r, j, x, r⟩ := by
  simp [inversions, List.mem_filterMap, atCell_iff]

theorem right_to_left (r : Nat) (ids : Array Int64) :
    (inversions r ids).Pairwise (fun x y => y.cell < x.cell) :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.right_to_left r ids

/-- Specializing the tree lookup to the original forest recovers its producer. -/
theorem original_groups (o : OwnerReport.Owner s) :
    groups (c := OwnerReport.catalogOf s) (OwnerReport.tree s) o = OwnerReport.produce o := by
  unfold groups OwnerReport.produce
  cases o.storage <;> rfl

theorem produced (d : Damage a bad file l) :
    List.Forall₂ (fun o g => groups d.evidence.tree o = .ok g) a.owners d.logical :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.produced d

/-- The limit applies to tagged issues before batching. -/
theorem cap_atoms (b : Batch) (n : Nat) : (b.cap n).atoms = b.atoms.take n := by
  simp [Batch.atoms, Batch.cap, List.take_append, List.map_take]

theorem cap_cap (b : Batch) (n m : Nat) : (b.cap n).cap m = b.cap (min m n) := by
  simp only [Batch.cap, List.take_take, List.length_take]
  congr 2
  omega

/-- Render the selected physical prefix together, then spend any remaining slots. -/
theorem cap_render (b : Batch) (n : Nat) :
    (b.cap n).render = physicalRows (b.physical.take n) ++
      (b.logical.map Report.Issue.message).take (n - b.physical.length) := by
  simp [Batch.render, Batch.cap, List.map_take]

theorem recover (b : Batch) (p : Profile) (m : Report.Budget) :
    (b.observe .full .unlimited).observe p m = b.observe p m := rfl

theorem limited (b : Batch) (p : Profile) (n : Nat) :
    b.observe p (.limited n) = (b.observe p .unlimited).cap (Report.effective n) := rfl

theorem recap (b : Batch) (p : Profile) {n m : Nat} (h : Report.effective m ≤ Report.effective n) :
    (b.observe p (.limited n)).cap (Report.effective m) = b.observe p (.limited m) := by
  rw [limited, cap_cap, min_eq_left h, limited]

/-- Even the smallest public limit exposes damage in both modes. -/
theorem physical_visible (d : Damage a bad file l) (p : Profile) (m : Report.Budget) :
    (d.batch.observe p m).physical ≠ [] := by
  cases m <;> simp [Batch.observe, Batch.cap, Damage.batch, d.nonempty, Nat.ne_of_gt (Report.effective_pos _)]

theorem rendered_length (b : Batch) (h : b.physical ≠ []) :
    b.render.length = 1 + b.logical.length := by
  simp [Batch.render, physicalRows, h, Nat.add_comm]

theorem selected {shape : Shape} (f : Frame c bad file l shape) {d : Schema.LeafCatalog.Binding}
    {xs : List (OwnerReport.Secondary c)} (hm : ∀ i ∈ xs, i.Matches d) :
    let pairs := xs.map (fun i => (Resolved.indexDef i.decl.binding, f.tree i.pos))
    WholeImage.IndexOrder.select d.row.name pairs = pairs :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.selected f hm

theorem project_trace {trees : Fin c.size → Assembly} {os : List (OwnerReport.Owner c)}
    {gs : List Groups} (hp : os.mapM (groups trees) = .ok gs) (p : Profile) :
    Report.project p (OwnerReport.trace gs) =
      gs.flatMap Groups.counts ++ Report.project p (gs.flatMap Groups.rows) :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.project_trace hp p

theorem phases (d : Damage a bad file l) (p : Profile) :
    Report.project p d.batch.logical =
      d.logical.flatMap Groups.counts ++ Report.project p (d.logical.flatMap Groups.rows) :=
  project_trace d.produced p

/-- One global budget across all three phases. Only the public limit is normalized. -/
theorem finite_rows (d : Damage a bad file l) (p : Profile) (n : Nat) :
    let k := Report.effective n
    let ps := d.batch.physical
    let cs := d.logical.flatMap Groups.counts
    let rs := Report.project p (d.logical.flatMap Groups.rows)
    (d.batch.observe p (.limited n)).render = physicalRows (ps.take k) ++
      (cs.take (k - ps.length) ++ rs.take (k - ps.length - cs.length)).map Report.Issue.message := by
  simp [Batch.observe, Batch.cap, Batch.render, phases, List.take_append]

/-! Target-only preparation and compatibility. -/

/-- At the same limits even a manually assembled strict target Snapshot is impossible. -/
theorem no_snapshot {shape : Shape} (f : Frame c bad file l shape) :
    ¬ Nonempty (WholeImage.Snapshot file l) :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.no_snapshot f

theorem template_mismatch (a : Plan s) (i : Slot s) (t : Prepared file i.val l)
    (ht : prepare file i.val l = .ok t) (hc : t.catalog ≠ OwnerReport.catalogOf s) :
    inspect a i file l = .error .catalog := by
  simp [inspect, frame, ht, hc, bind, Except.bind, throw, throwThe]
  rfl

theorem target_stop {k : Nat} {e : Stop} (h : prepare file k l = .error e) (supply : Supply) :
    inspectTarget file k supply l = .error e := by
  simp [inspectTarget, h, bind, Except.bind]

/-- The returned coherent and covering selection contains exactly the proposed roles. -/
theorem supplied {k : Nat} {supply : Supply} {x : Observation file k l}
    (h : inspectTarget file k supply l = .ok x) : supply x.catalog = .ok x.roles.owners :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.supplied h

/-- The catalog view is forced by the target bytes and limits. -/
theorem catalog_unique {v : Catalog} {j : Fin v.size} (f : Frame c bad file l) (g : Frame v j file l) :
    c = v :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.catalog_unique f g

theorem prepare_complete (f : Frame c bad file l) :
    ∃ t, prepare file bad.val l = .ok t :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.prepare_complete f

/-- On matching catalogs and roles both paths produce the same tagged batch
or the same stop. The equality precedes mode projection, limits and rendering. -/
theorem overlap (a : Plan s) (i : Slot s) (supply : Supply)
    (hs : supply (OwnerReport.catalogOf s) = .ok a.owners)
    (hc : ∀ t, prepare file i.val l = .ok t → t.catalog = OwnerReport.catalogOf s) :
    (inspectTarget file i.val supply l).map Observation.batch =
      (inspect a i file l).map Damage.batch :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.overlap a i supply hs hc

/-- Recover any compatible damage witness using only the target and proposed
roles. Both preparation success and catalog equality follow from the evidence. -/
theorem from_witness (d : Damage a bad file l) (supply : Supply)
    (hs : supply c = .ok a.owners) :
    ∃ x, inspectTarget file bad.val supply l = .ok x ∧ x.batch = d.batch :=
  Proofs.Formats.Sqlite.Integrity.LeafOrder.from_witness d supply hs

end Silmaril.Formats.Sqlite.Integrity.LeafOrder
