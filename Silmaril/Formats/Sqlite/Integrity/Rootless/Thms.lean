module
public import Silmaril.Formats.Sqlite.Integrity.Rootless.Reference
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.Rootless

public section
namespace Silmaril.Formats.Sqlite.Integrity.Rootless

open BTree.Wire.Tree (Limits)
variable {file : Bytes} {limits : Limits} {schema : Schema}

/-- Exact ordered list, including multiplicities. Inserting a rootless
row cannot erase, reorder or merge any of the live claims. -/
theorem Source.claim_roots (s : Source file limits) :
    s.claims.trees.map (·.root) = 1 :: s.cells.filterMap WholeImage.rootOf? :=
  Proofs.Formats.Sqlite.Integrity.Rootless.claim_roots s

theorem Source.insert_rootless {other : Bytes} (s : Source file limits) (t : Source other limits)
    {before after : List Cell} {c : Cell} (hs : s.cells = before ++ after)
    (ht : t.cells = before ++ c :: after) (hc : WholeImage.rootOf? c = none) :
    t.claims.trees.map (·.root) = s.claims.trees.map (·.root) := by
  rw [t.claim_roots, s.claim_roots, ht, hs]
  simp [hc]

theorem Source.omitted (s : Source file limits) {c : Cell}
    (hm : c ∈ s.cells) (hn : WholeImage.rootOf? c = none) :
    ∃ r, SchemaRow.ofRecord? c.record = some r ∧ r.rootPage = 0 ∧
      (r.type = "view" ∨ r.type = "trigger") :=
  Proofs.Formats.Sqlite.Integrity.Rootless.omitted s hm hn

theorem Checked.exact (c : Checked schema file limits) :
    Ownership.Exact (.ofImage c.source.free.image) c.source.claims :=
  (WholeImage.ownership_sound c.owned).1

theorem Checked.mapped (c : Checked schema file limits)
    (ha : c.source.free.image.header.autoVacuum = true) :
    PointerMap.Agrees c.source.free.image c.source.claims (WholeImage.edgesOf c.source.trees) :=
  (WholeImage.ownership_sound c.owned).2 ha

theorem Checked.largest (c : Checked schema file limits)
    (ha : c.source.free.image.header.autoVacuum = true) :
    (1 :: c.source.cells.filterMap WholeImage.rootOf?).foldl max 0 =
      c.source.free.image.header.largestRoot := by
  rw [← c.source.claim_roots]
  exact (c.mapped ha).largest

theorem Checked.catalog_root_mapped (c : Checked schema file limits)
    (ha : c.source.free.image.header.autoVacuum = true) {n : Nat}
    (hm : n ∈ c.source.cells.filterMap WholeImage.rootOf?) :
    File.pointerEntry? c.source.free.image n = some ⟨.root, 0⟩ :=
  Proofs.Formats.Sqlite.Integrity.Rootless.catalog_root_mapped c ha hm

theorem pass_iff (schema : Schema) (file : Bytes) (limits : Limits) (p : Profile) (b : Report.Budget) :
    run schema file p b limits = .ok ⟨[], 0⟩ ↔ ∃ c, scan schema file limits = .ok c ∧
      WholeImage.Logical p schema.stored c.logical.tables :=
  Proofs.Formats.Sqlite.Integrity.Rootless.pass_iff schema file limits p b

theorem pass_budget (p : Profile) (b : Report.Budget) :
    run schema file p b limits = .ok ⟨[], 0⟩ ↔
      run schema file p .unlimited limits = .ok ⟨[], 0⟩ := by
  rw [pass_iff, pass_iff]

theorem full_implies_quick (b q : Report.Budget)
    (h : run schema file .full b limits = .ok ⟨[], 0⟩) :
    run schema file .quick q limits = .ok ⟨[], 0⟩ := by
  obtain ⟨c, hc, full⟩ := (pass_iff schema file limits .full b).mp h
  exact (pass_iff schema file limits .quick q).mpr ⟨c, hc, full.1⟩

theorem recover (schema : Schema) (file : Bytes) (limits : Limits) (p : Profile) (b : Report.Budget) :
    run schema file p b limits =
      (run schema file .full .unlimited limits).map (fun v => Report.observe p b v.issues) := by
  unfold run
  cases scan schema file limits <;> rfl

theorem recap (schema : Schema) (file : Bytes) (limits : Limits) (p : Profile)
    {m n : Nat} (h : Report.effective m ≤ Report.effective n) :
    (run schema file p (.limited n) limits).map (Report.View.cap (Report.effective m)) =
      run schema file p (.limited m) limits := by
  unfold run
  cases scan schema file limits <;> simp [Except.map, Report.recap p _ h]

theorem prepare_stop {e : WholeImage.Stop} (h : prepare file limits = .error e)
    (p : Profile) (b : Report.Budget) :
    run schema file p b limits = .error e ∧ Reference.run schema file p b limits = .error e := by
  unfold run scan Reference.run Reference.scan
  rw [h]
  exact ⟨rfl, rfl⟩

theorem ownership_stop {s : Source file limits} {e : WholeImage.Stop}
    (h : prepare file limits = .ok s) (ho : s.ownership = .error e) (p : Profile) (b : Report.Budget) :
    run schema file p b limits = .error e := by
  simp only [run, scan, h, bind, Except.bind]
  unfold inspect
  split <;> simp_all [Except.map]

namespace Reference

theorem visible_iff (t : Trace) (a : Atom) :
    a ∈ t.visible ↔ a ∈ t.findings ∧ (t.roots.head? ≠ some 0 ∨ a.global = false) := by
  unfold Trace.visible
  split <;> simp_all

theorem unlimited_iff (p : Profile) (t : Trace) (a : Atom) :
    a ∈ observe p .unlimited t ↔ a ∈ t.findings ∧
      (t.roots.head? ≠ some 0 ∨ a.global = false) ∧ (p = .full ∨ a.shared = true) := by
  cases p <;> simp [observe, cap, project, visible_iff, and_assoc]

theorem empty_iff (p : Profile) (b : Report.Budget) (t : Trace) :
    observe p b t = [] ↔ observe p .unlimited t = [] := by
  cases b <;> simp [observe, cap, Nat.ne_of_gt (Report.effective_pos _)]

theorem empty_budget (p : Profile) (b : Report.Budget) :
    run schema file p b limits = .ok [] ↔ run schema file p .unlimited limits = .ok [] := by
  unfold run
  cases scan schema file limits <;> simp [Except.map, empty_iff p b]

theorem quick_sublist (t : Trace) :
    (observe .quick .unlimited t).Sublist (observe .full .unlimited t) := List.filter_sublist

theorem saturates (p : Profile) (n : Nat) (t : Trace)
    (h : (observe p .unlimited t).length ≤ Report.effective n) :
    observe p (.limited n) t = observe p .unlimited t := List.take_of_length_le h

theorem unlimited_prefix (p : Profile) (n : Nat) (t : Trace) :
    observe p (.limited n) t <+: observe p .unlimited t := List.take_prefix _ _

theorem limited_prefix (p : Profile) {m n : Nat} (h : Report.effective m ≤ Report.effective n)
    (t : Trace) : observe p (.limited m) t <+: observe p (.limited n) t :=
  List.take_prefix_take_left h

theorem recap (schema : Schema) (file : Bytes) (limits : Limits) (p : Profile)
    {m n : Nat} (h : Report.effective m ≤ Report.effective n) :
    (run schema file p (.limited n) limits).map (cap (.limited m)) =
      run schema file p (.limited m) limits := by
  unfold run
  cases scan schema file limits <;> simp [Except.map, observe, cap, List.take_take, min_eq_left h]

/-- Recovery stays within the diagnostic API. Hidden globals cannot be
recovered from even an unlimited full SQL observation. -/
theorem recover (schema : Schema) (file : Bytes) (limits : Limits) (p : Profile) (b : Report.Budget) :
    run schema file p b limits =
      (run schema file .full .unlimited limits).map (fun xs => cap b (project p xs)) := by
  unfold run
  cases scan schema file limits <;> rfl

theorem leading_zero_hides_root (b : Report.Budget) :
    observe .full b ⟨[0, 3, 1], [.root 3 ⟨.free, 0⟩]⟩ = [] ∧
      observe .full b ⟨[3, 0, 1], [.root 3 ⟨.free, 0⟩]⟩ ≠ [] := by
  simp only [ne_eq, empty_iff .full b]
  decide

end Reference
end Silmaril.Formats.Sqlite.Integrity.Rootless
