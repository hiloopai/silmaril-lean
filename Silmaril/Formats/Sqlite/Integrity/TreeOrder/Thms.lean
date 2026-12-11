module
public import Silmaril.Formats.Sqlite.Integrity.TreeOrder.Defs
public import Silmaril.Formats.Sqlite.Integrity.LeafOrder.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.TreeOrder

public section
namespace Silmaril.Formats.Sqlite.Integrity.TreeOrder
open BTree.Wire.Tree (Assembly Limits PhysicalTree PageEvidence CellEvidence)
open LeafOrder (Batch Inversion)
open OwnerReport (Groups)
variable {file : Bytes} {k : Nat} {l : Limits}

/-- On this physical profile the only remaining layout test is rowid order. -/
theorem branch_layout {image : File.Image} {a : Assembly}
    (h : branched image a = true) (ht : a.family = .table) :
    WholeImage.layoutOk image a = WholeImage.rowidOrder a.entries :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.branch_layout h ht

theorem scope (x : Observation file k l) :
    let f := x.prepared.evidence
    x.tree.family = .table ∧ branched f.free.image x.tree = true ∧
      ∀ i, (f.tree i).root ≠ x.tree.root → LeafOrder.plain f.free.image (f.tree i) = true :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.scope x

theorem leaf_visit (p : PageEvidence) (vs : List Visit) (h : route? (.leaf p) = some vs) :
    ∃ b, vs = [.leaf b] ∧ b.page = p.number ∧ b.ids.Nodup ∧
      List.Forall₂ (fun c x => c.rowid? = some x) p.cells b.ids :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.leaf_visit p vs h

theorem node_visit (p : PageEvidence) (ts : List PhysicalTree) (vs : List Visit)
    (h : route? (.node p ts) = some vs) :
    p.kind = .tableInterior ∧ ts.map PhysicalTree.number = p.children ∧
      ∃ right, p.header.rightChild? = some right ∧ between? p.number right ts p.cells = some vs := by
  simpa [route?, guard, Option.bind_eq_some_iff, and_assoc] using h

theorem right_visit (page right : Nat) (t : PhysicalTree) (vs : List Visit) :
    between? page right [t] [] = some vs ↔ t.number = right ∧ route? t = some vs := by
  simp [between?]

/-- The entire right part precedes this left child. The separator is retained in the itinerary. -/
theorem child_schedule (root page right : Nat) (t : PhysicalTree) (ts : List PhysicalTree)
    (c : CellEvidence) (cs : List CellEvidence) (vs : List Visit)
    (h : between? page right (t :: ts) (c :: cs) = some vs) :
    ∃ key left rest, c.leftChild? = some t.number ∧ c.rowid? = some key ∧
      route? t = some left ∧ between? page right ts cs = some rest ∧
      vs = left ++ .separator page c.index key :: rest ∧
      schedule root vs = schedule root rest ++ schedule root left :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.child_schedule root page right t ts c cs vs h

theorem local_sites (b : Run) (root : Nat) (i : Inversion) :
    i ∈ b.issues root ↔ ∃ j < b.ids.length - 1, ∃ x y,
      b.ids[j]? = some x ∧ b.ids[j + 1]? = some y ∧ x.toInt ≥ y.toInt ∧ i = ⟨root, j, x, b.page⟩ :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.local_sites b root i

theorem local_order (b : Run) (root : Nat) :
    (b.issues root).Pairwise (fun x y => y.cell < x.cell) := by
  simpa [Run.issues, List.pairwise_map] using LeafOrder.right_to_left root b.ids.toArray

/-- All inherited upper bounds and strict separator checks pass. The only
physical messages are local inversions in reverse traversal order. -/
theorem boundary_schedule (root : Nat) (lo : Int) (vs : List Visit) (h : ranges lo vs = true) :
    ∃ first, lo < first ∧ boundaries? root vs = some (first, schedule root vs) :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.boundary_schedule root lo vs h

/-- Each visit key corresponds to the original Wire entry in forward order. Separators are not rows. -/
theorem forward (x : Observation file k l) :
    List.Forall₂ (fun e key => key? e = some key) x.tree.entries (x.path.visits.flatMap Visit.keys) :=
  List.mapM_eq_some_iff_forall₂.mp x.path.forward

/-- The shared table decoder preserves the original forward ordinals, with no separator rows. -/
theorem logical_ids {a : Assembly} (w : Walk a) {cs : List Cell} (hc : WholeImage.tableCells? a = some cs) :
    cs.map (fun c => c.rowid.map Int64.toInt) = (w.visits.flatMap Visit.ids).map (fun id => some id.toInt) :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.logical_ids w hc

theorem logical_count {a : Assembly} (w : Walk a) {cs : List Cell} (hc : WholeImage.tableCells? a = some cs) :
    cs.length = (w.visits.map (fun v => v.ids.length)).sum := by
  simpa [List.length_flatMap] using congrArg List.length (logical_ids w hc)

theorem no_snapshot (x : Observation file k l) : ¬ Nonempty (WholeImage.Snapshot file l) :=
  LeafOrder.no_snapshot x.prepared.evidence

theorem rejected (x : Observation file k l) :
    WholeImage.read file l = .error (.layout x.tree.root) := by
  rw [Observation.tree, (LeafOrder.bindings x.prepared.evidence _).1]
  exact x.prepared.evidence.rejected

theorem coverage (x : Observation file k l) :
    let f := x.prepared.evidence
    let slots := x.roles.owners.flatMap OwnerReport.Owner.slots
    (slots.map f.tree).Perm f.trees ∧ (1 :: slots.map (fun i => (f.tree i).root)).Nodup :=
  LeafOrder.coverage x.prepared.evidence x.roles

theorem schedule_checked (x : Observation file k l) :
    ∃ first, boundaries? x.tree.root x.path.visits = some (first, x.batch.physical) := by
  obtain ⟨first, _, he⟩ := boundary_schedule x.tree.root _ _ x.path.interval
  exact ⟨first, he⟩

theorem visible (x : Observation file k l) (p : Profile) (m : Report.Budget) :
    (x.batch.observe p m).physical ≠ [] := by
  have h : x.batch.physical ≠ [] := x.path.nonempty
  cases m <;> simp [Batch.observe, Batch.cap, h, Nat.ne_of_gt (Report.effective_pos _)]

/-- Group the selected physical issues once. Charge each issue before any count or row. -/
theorem finite_rows (x : Observation file k l) (p : Profile) (n : Nat) :
    let m := Report.effective n
    let ps := x.batch.physical
    let cs := x.logical.flatMap Groups.counts
    let rs := Report.project p (x.logical.flatMap Groups.rows)
    (x.batch.observe p (.limited n)).render = LeafOrder.physicalRows (ps.take m) ++
      (cs.take (m - ps.length) ++ rs.take (m - ps.length - cs.length)).map Report.Issue.message := by
  simp [Batch.observe, Batch.cap, Batch.render, Observation.batch, LeafOrder.project_trace x.produced, List.take_append]

/-- Every pair of keys from distinct visits satisfies the shared signed
order rule, including keys hidden from the returned boundary. -/
theorem separated {a : Assembly} (w : Walk a) :
    w.visits.Pairwise (fun v u => ∀ x ∈ v.keys, ∀ y ∈ u.keys, x.Step y) :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.separated w

/-- An out-of-range key prevents even an observation with a small limit. -/
theorem interval_stop {a : Assembly} {vs : List Visit}
    (h : route? a.tree = some vs) (hr : ranges floorKey vs = false) :
    walk a = .error .interval := by
  unfold walk
  split <;> grind

theorem walk_stop {t : LeafOrder.Prepared file k l shape} {e : Stop}
    (h : LeafOrder.prepareWith shape file k l = .ok t)
    (hw : walk (t.evidence.tree ⟨k, t.bound⟩) = .error e) (supply : LeafOrder.Supply) :
    inspectTarget file k supply l = .error e := by
  simp [inspectTarget, h, hw, Except.mapError, bind, Except.bind]

end Silmaril.Formats.Sqlite.Integrity.TreeOrder
