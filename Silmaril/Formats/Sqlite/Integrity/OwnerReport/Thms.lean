module
public import Silmaril.Formats.Sqlite.Integrity.OwnerReport.Defs
public import Silmaril.Formats.Sqlite.Integrity.Clustered.Diagnostic.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.OwnerReport

public section
namespace Silmaril.Formats.Sqlite.Integrity.OwnerReport
open Report (Budget View)
variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : WholeImage.Snapshot file limits}

theorem select_self {c : Catalog} (a : Selection c) : select c a.owners = .ok a := by
  simp [select, dite_eq_left a.coherent, a.covers, a.order]

theorem select_exact {c : Catalog} (os : List (Owner c)) (a : Selection c) :
    select c os = .ok a ↔ os = a.owners := by
  constructor
  · intro h; unfold select at h; grind
  · rintro rfl; exact select_self a

theorem certify_iff (os : List (Owner s)) :
    (∃ a, certify s os = .ok a ∧ a.owners = os) ↔
    (∀ o ∈ os, o.Matches) ∧ Covers s os ∧ ScanOrder os := by
  constructor
  · rintro ⟨a, _, rfl⟩; exact ⟨a.coherent, a.covers, a.order⟩
  · rintro ⟨hm, hc, ho⟩
    exact ⟨⟨os, hm, hc, ho⟩, by simp [certify, select, hc, ho, dite_eq_left hm, Except.map], rfl⟩

theorem slot_read (s : WholeImage.Snapshot file limits) (i : Slot s) :
    WholeImage.rootOf? (cell s i) = some (tree s i).root ∧
    BTree.Wire.Tree.assembleImage s.free.image (tree s i).root limits = .ok (tree s i) :=
  ⟨s.forest.roots _ (List.get_mem _ _), (s.forest.objects.get i).2.read⟩

/-- Each original catalog cell stays paired with its complete assembly. -/
theorem Plan.bindings (a : Plan s) :
    ((a.owners.flatMap Owner.slots).map s.forest.objects.get).Perm s.forest.objects := by
  simpa only [catalogOf, List.map_get_finRange] using a.covers.1.map s.forest.objects.get

theorem Plan.disjoint (a : Plan s) :
    (1 :: (a.owners.flatMap Owner.slots).map (fun i => (tree s i).root)).Nodup :=
  a.covers.2.1

/-- Both lists reverse increasing catalog positions, not root numbers. -/
theorem Plan.load_order (a : Plan s) :
    a.owners.reverse.Pairwise (fun x y => x.pos < y.pos) ∧
    ∀ o ∈ a.owners, o.indexes.reverse.Pairwise (fun x y => x.pos < y.pos) :=
  ⟨List.pairwise_reverse.mpr a.order.2.1,
   fun o ho => List.pairwise_reverse.mpr (a.order.2.2 o ho).2⟩

theorem selected {d : Schema.LeafCatalog.Binding} {xs : List (Secondary s)}
    (hm : ∀ i ∈ xs, i.Matches d) :
    WholeImage.IndexOrder.select d.row.name (xs.map Secondary.pair) = xs.map Secondary.pair :=
  Proofs.Formats.Sqlite.Integrity.OwnerReport.selected hm

theorem inspected (a : Plan s) (gs : List Groups) :
    inspect a = .ok gs ↔ List.Forall₂ (fun o g => produce o = .ok g) a.owners gs :=
  List.mapM_eq_ok_iff_forall₂

theorem singleton (a : Plan s) {o : Owner s} (h : a.owners = [o]) (p : Profile) (m : Budget) :
    check a p m = (produce o).map (fun g => Report.observe p m (g.counts ++ g.rows)) := by
  simp only [check, inspect, h, List.mapM_cons]
  cases produce o <;> simp [trace, Except.map, bind, Except.bind, pure, Except.pure]

theorem rowid_result {schema : Report.Schema} {t : Report.TableData} {g : Groups}
    (h : rowidGroups schema t = .ok g) :
    g.counts = Report.countIssues t ∧ Report.rowIssues schema t = .ok g.rows ∧
    (Report.project .quick (g.counts ++ g.rows) = [] ↔ WholeImage.Quick schema [t]) ∧
    (g.counts ++ g.rows = [] ↔ WholeImage.Full schema [t]) :=
  Proofs.Formats.Sqlite.Integrity.OwnerReport.rowid_result h

theorem rowid_singleton {schema : Report.Schema} {t : Report.TableData} {g : Groups}
    (h : rowidGroups schema t = .ok g) :
    WholeImage.issues schema [t] = .ok (trace [g]) := by
  obtain ⟨hc, hr, _⟩ := rowid_result h
  simp [WholeImage.issues, List.mapM_cons, hr, trace, hc, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Repackage a successful audited one-owner trace, including a negative
report, without another row or index interpretation. -/
theorem rowid_checked {schema : Report.Schema} {t : Report.TableData} {xs : List Report.Issue}
    (h : WholeImage.issues schema [t] = .ok xs)
    (hq : Report.project .quick xs = [] ↔ WholeImage.Quick schema [t])
    (hf : xs = [] ↔ WholeImage.Full schema [t]) :
    ∃ g, rowidGroups schema t = .ok g ∧ trace [g] = xs :=
  Proofs.Formats.Sqlite.Integrity.OwnerReport.rowid_checked h hq hf

theorem primary_result (n : Schema.Clustered.Names) (a : BTree.Wire.Tree.Assembly) (g : Groups) :
    primaryGroups n a = .ok g ↔ ∃ ts,
      List.Forall₂ (fun e t => Clustered.Diagnostic.record? e = some t) a.entries ts ∧
        g = ⟨[], Clustered.Diagnostic.trace n ts⟩ :=
  Proofs.Formats.Sqlite.Integrity.OwnerReport.primary_result n a g

/-- The old diagnostic binding supplies exactly the same terms and trace. -/
theorem primary_singleton (b : Schema.Clustered.Binding s) (p : Profile) (m : Budget) :
    (primaryGroups b.names b.tree.assembly).map (fun g => Report.observe p m (trace [g])) =
      (Clustered.Diagnostic.check b p m).mapError (fun _ => Stop.projection) := by
  unfold primaryGroups Clustered.Diagnostic.check Clustered.Diagnostic.terms?
  cases b.tree.assembly.entries.mapM Clustered.Diagnostic.record? <;> simp [trace, Except.map, Except.mapError]

theorem primary_check (a : Plan s) (b : Schema.Clustered.Binding s) (i : Slot s)
    (h : a.owners = [⟨i, .primary b.names⟩]) (p : Profile) (m : Budget) :
    check a p m = (Clustered.Diagnostic.check b p m).mapError (fun _ => Stop.projection) := by
  rw [singleton a h]
  have hi : s.forest.objects.get i ∈ [(b.cell, b.tree)] := by rw [← b.sole]; exact List.get_mem _ _
  simpa [produce, tree, List.mem_singleton.mp hi, trace] using primary_singleton b p m

theorem group_tags {a : Plan s} {gs : List Groups} (h : inspect a = .ok gs) :
    (∀ i ∈ gs.flatMap Groups.counts, isCount i = true ∧ i.shared = true ∧ i.btree = false) ∧
    (∀ i ∈ gs.flatMap Groups.rows, isCount i = false ∧ i.btree = false) :=
  Proofs.Formats.Sqlite.Integrity.OwnerReport.group_tags h

theorem phases {a : Plan s} {gs : List Groups} (h : inspect a = .ok gs) (p : Profile) :
    Report.project p (trace gs) = gs.flatMap Groups.counts ++ Report.project p (gs.flatMap Groups.rows) := by
  have hc := List.filter_eq_self.mpr (fun i hi => ((group_tags h).1 i hi).2.1)
  cases p <;> simp [trace, Report.project, hc]

/-- Subtract atomic count errors before allocating any slots to row errors. -/
theorem finite_phases {a : Plan s} {gs : List Groups} (h : inspect a = .ok gs) (p : Profile) (n : Nat) :
    let cs := gs.flatMap Groups.counts
    let rs := Report.project p (gs.flatMap Groups.rows)
    let m := Report.effective n
    check a p (.limited n) = .ok ⟨cs.take m ++ rs.take (m - cs.length), cs.length + rs.length⟩ := by
  simp [check, h, Except.map, Report.observe, phases h, Report.View.cap, List.take_append]

theorem all_clean {a : Plan s} {gs : List Groups} (h : inspect a = .ok gs) (p : Profile) (m : Report.Budget) :
    check a p m = .ok ⟨[], 0⟩ ↔
      ∀ g ∈ gs, Report.Clean p (g.counts ++ g.rows) :=
  Proofs.Formats.Sqlite.Integrity.OwnerReport.all_clean h p m

theorem recover (a : Plan s) (p : Profile) (m : Budget) :
    check a p m = (check a .full .unlimited).map (fun v => Report.observe p m v.issues) := by
  unfold check
  cases inspect a <;> rfl

theorem full_implies_quick (a : Plan s) (m n : Budget) (h : check a .full m = .ok ⟨[], 0⟩) :
    check a .quick n = .ok ⟨[], 0⟩ := by
  cases hg : inspect a with
  | error _ => simp [check, hg, Except.map] at h
  | ok gs => exact (all_clean hg ..).mpr (fun g hm i hi => ⟨rfl, ((all_clean hg ..).mp h g hm i hi).2⟩)

theorem limited_eq_cap (a : Plan s) (p : Profile) (n : Nat) :
    check a p (.limited n) = (check a p .unlimited).map (Report.View.cap (Report.effective n)) := by
  unfold check
  cases inspect a <;> rfl

theorem recap (a : Plan s) (p : Profile) {m n : Nat} (h : Report.effective m ≤ Report.effective n) :
    (check a p (.limited n)).map (Report.View.cap (Report.effective m)) = check a p (.limited m) := by
  unfold check
  cases inspect a <;> simp [Except.map, Report.recap p _ h]

theorem unlimited_refines (a : Plan s) {p : Profile} {v : View}
    (h : check a p .unlimited = .ok v) (n : Nat) :
    ∃ w, check a p (.limited n) = .ok w ∧ v.Refines w := by
  rw [limited_eq_cap, h]
  exact ⟨_, rfl, rfl, List.take_prefix _ _⟩

theorem producer_stop (a : Plan s) {e : Stop} (h : inspect a = .error e) (p : Profile) (m : Budget) :
    check a p m = .error e := by simp [check, h, Except.map]

variable (supply : (s : WholeImage.Snapshot file limits) → Except Stop (Plan s))

theorem run_checked {a : Plan s} (hr : WholeImage.read file limits = .ok s)
    (ha : supply s = .ok a) (p : Profile) (m : Budget) :
    run file limits supply p m = check a p m := by simp [run, hr, ha, Except.bind]

theorem physical_stop {e : WholeImage.Stop} (h : WholeImage.read file limits = .error e)
    (p : Profile) (m : Budget) : run file limits supply p m = .error (.physical e) := by
  simp [run, h]

theorem run_recover (p : Profile) (m : Budget) :
    run file limits supply p m =
      (run file limits supply .full .unlimited).map (fun v => Report.observe p m v.issues) := by
  unfold run
  split <;> first | rfl | (rename_i s _; cases supply s <;> first | rfl | exact recover ..)

end Silmaril.Formats.Sqlite.Integrity.OwnerReport
