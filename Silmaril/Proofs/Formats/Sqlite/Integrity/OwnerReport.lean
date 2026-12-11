module
public import Silmaril.Formats.Sqlite.Integrity.OwnerReport.Defs
import Silmaril.Formats.Sqlite.Integrity.Clustered.Diagnostic.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.OwnerReport
open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.OwnerReport
open Report (Issue)
open Clustered.Diagnostic (Terms)

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : WholeImage.Snapshot file limits}

private theorem origin {α β : Type} {R : α → β → Prop} {xs ys} (h : List.Forall₂ R xs ys)
    {y} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_cons.mp hy with rfl | ht
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨x, hx, hr⟩ := ih ht
      exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

private def LogicalRow (i : Issue) : Prop := isCount i = false ∧ i.btree = false

private theorem primary_tags (n : Schema.Clustered.Names) (k : Nat) (prev : Option Terms)
    (ts : List Terms) : ∀ i ∈ Clustered.Diagnostic.walk n k prev ts, LogicalRow i := by
  induction ts generalizing k prev with
  | nil => simp [Clustered.Diagnostic.walk]
  | cons t ts ih =>
    intro i hi
    rw [Clustered.Diagnostic.walk, List.mem_append, List.mem_append] at hi
    rcases hi with (h | h) | h
    · cases prev <;> simp only [Clustered.Diagnostic.order] at h
      · contradiction
      · split at h <;> simp_all [LogicalRow, isCount, Issue.btree]
    · unfold Clustered.Diagnostic.nulls at h
      split at h <;> split at h <;> simp_all [LogicalRow, isCount, Issue.btree]
      rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · exact ih _ _ _ h

private theorem counts_tag (t : Report.TableData) (i : Issue) (h : i ∈ Report.countIssues t) :
    isCount i = true := by
  obtain ⟨idx, _, hi⟩ := List.mem_filterMap.mp h
  split at hi <;> cases hi
  rfl

private theorem index_tag (t : TableDef) (idx : Report.IndexData) (r : Row) (k : Nat)
    (i : Issue) (hi : i ∈ Report.indexIssues t idx r k) : LogicalRow i := by
  have h := ((Report.project_empty ..).mp (Report.indexIssues_bound t idx r k).2 i hi).2
  cases i <;> simp_all [Issue.shared, LogicalRow, isCount, Issue.btree]

private theorem rows_tag {schema : Report.Schema} {t : Report.TableData} {rows : List Issue}
    (h : Report.rowIssues schema t = .ok rows) (i : Issue) (hi : i ∈ rows) : LogicalRow i := by
  unfold Report.rowIssues at h
  dsimp only at h
  split at h <;> try contradiction
  simp only [bind, Except.bind, pure, Except.pure] at h

  split at h
  · contradiction
  next gs hg =>
    cases h
    obtain ⟨ys, hy, hi⟩ := List.mem_flatten.mp hi
    obtain ⟨rk, _, eq⟩ := origin (List.mapM_eq_ok_iff_forall₂.mp hg) hy
    split at eq
    · cases eq
      rw [List.mem_append, List.mem_append] at hi
      rcases hi with (hn | hc) | hx
      · obtain ⟨col, _, hc⟩ := List.mem_filterMap.mp hn
        split at hc <;> cases hc
        exact ⟨rfl, rfl⟩
      · split at hc
        · contradiction
        · cases List.mem_singleton.mp hc
          exact ⟨rfl, rfl⟩
      · obtain ⟨idx, _, hx⟩ := List.mem_flatMap.mp hx
        exact index_tag _ _ _ _ _ hx
    · contradiction

theorem rowid_result {schema : Report.Schema} {t : Report.TableData} {g : Groups}
    (h : rowidGroups schema t = .ok g) :
    g.counts = Report.countIssues t ∧ Report.rowIssues schema t = .ok g.rows ∧
    (Report.project .quick (g.counts ++ g.rows) = [] ↔ WholeImage.Quick schema [t]) ∧
    (g.counts ++ g.rows = [] ↔ WholeImage.Full schema [t]) := by
  unfold rowidGroups at h
  split at h
  · contradiction
  next rows hr =>
    dsimp only at h
    split at h
    · cases h
      exact ⟨rfl, hr, by assumption⟩
    · contradiction

theorem tagged {o : Owner s} {g : Groups} (h : produce o = .ok g) : g.Tagged := by
  unfold produce at h
  split at h
  · unfold primaryGroups at h
    split at h
    · contradiction
    · cases h
      exact ⟨by simp, primary_tags _ 1 none _⟩
  · split at h
    · contradiction
    · obtain ⟨hc, hr, _⟩ := rowid_result h
      exact ⟨by rw [hc]; exact counts_tag _, rows_tag hr⟩

theorem group_tags {a : Plan s} {gs : List Groups} (h : inspect a = .ok gs) :
    (∀ i ∈ gs.flatMap Groups.counts, isCount i = true ∧ i.shared = true ∧ i.btree = false) ∧
    (∀ i ∈ gs.flatMap Groups.rows, isCount i = false ∧ i.btree = false) := by
  have ht : ∀ g ∈ gs, g.Tagged := by
    intro g hg
    obtain ⟨o, _, ho⟩ := origin (List.mapM_eq_ok_iff_forall₂.mp h) hg
    exact tagged ho
  constructor
  · intro i hi
    obtain ⟨g, hg, hi⟩ := List.mem_flatMap.mp hi
    have hc := (ht g hg).1 _ hi
    cases i <;> simp_all [isCount, Issue.shared, Issue.btree]
  · intro i hi
    obtain ⟨g, hg, hi⟩ := List.mem_flatMap.mp hi
    exact (ht g hg).2 _ hi

theorem selected {d : Schema.LeafCatalog.Binding} {xs : List (Secondary s)}
    (hm : ∀ i ∈ xs, i.Matches d) :
    WholeImage.IndexOrder.select d.row.name (xs.map Secondary.pair) = xs.map Secondary.pair := by
  apply List.filter_eq_self.mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hn := congrArg (fun p => p.1.name) (hm i hi).1
  change i.decl.owner.row.name = d.row.name at hn
  simp [Secondary.pair, Resolved.indexDef, SameName, hn]

theorem all_clean {a : Plan s} {gs : List Groups} (h : inspect a = .ok gs) (p : Profile) (m : Report.Budget) :
    OwnerReport.check a p m = .ok ⟨[], 0⟩ ↔
      ∀ g ∈ gs, Report.Clean p (g.counts ++ g.rows) := by
  have he : Report.observe p m (trace gs) = ⟨[], 0⟩ ↔ Report.Clean p (trace gs) := by
    rw [← Report.project_empty]
    cases m <;> simp [Report.observe, Report.View.cap, Nat.ne_of_gt (Report.effective_pos _)]
  simp only [OwnerReport.check, h, Except.map, Except.ok.injEq, he]
  simp only [Report.Clean, trace, List.mem_append, List.mem_flatMap]
  constructor
  · intro ok g hg i hi
    apply ok i
    rcases hi with hc | hr
    · exact Or.inl ⟨g, hg, hc⟩
    · exact Or.inr ⟨g, hg, hr⟩
  · intro ok i hi
    rcases hi with ⟨g, hg, hc⟩ | ⟨g, hg, hr⟩
    · exact ok g hg i (.inl hc)
    · exact ok g hg i (.inr hr)

theorem primary_result (n : Schema.Clustered.Names) (a : BTree.Wire.Tree.Assembly) (g : Groups) :
    primaryGroups n a = .ok g ↔ ∃ ts,
      List.Forall₂ (fun e t => Clustered.Diagnostic.record? e = some t) a.entries ts ∧
        g = ⟨[], Clustered.Diagnostic.trace n ts⟩ := by
  simp only [← List.mapM_eq_some_iff_forall₂, primaryGroups]
  cases a.entries.mapM Clustered.Diagnostic.record? <;> simp [eq_comm]

theorem rowid_checked {schema : Report.Schema} {t : Report.TableData} {xs : List Issue}
    (h : WholeImage.issues schema [t] = .ok xs)
    (hq : Report.project .quick xs = [] ↔ WholeImage.Quick schema [t])
    (hf : xs = [] ↔ WholeImage.Full schema [t]) :
    ∃ g, rowidGroups schema t = .ok g ∧ trace [g] = xs := by
  cases hr : Report.rowIssues schema t with
  | error e => simp [WholeImage.issues, List.mapM_cons, hr, Except.mapError, bind, Except.bind] at h
  | ok rs =>
    have eq : Report.countIssues t ++ rs = xs := by
      simpa [WholeImage.issues, List.mapM_cons, hr, Except.mapError, bind, Except.bind, pure, Except.pure]
        using h
    refine ⟨⟨_, rs⟩, ?_, by simpa [trace] using eq⟩
    simp only [rowidGroups, hr, eq, hq, hf, and_self, ite_true]

end Silmaril.Proofs.Formats.Sqlite.Integrity.OwnerReport
