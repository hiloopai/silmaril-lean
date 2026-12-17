module
public import Silmaril.Formats.Sqlite.Integrity.Clustered.Defs
public import Silmaril.Formats.Sqlite.Schema.Clustered.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.Clustered

public section
namespace Silmaril.Formats.Sqlite.Integrity.Clustered
open Schema.Clustered (Binding OrderedKeys UniqueKeys)

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : WholeImage.Snapshot file limits}

theorem trace_empty (table : String) (rows : List Schema.Clustered.Row) :
    trace table rows = [] ↔ OrderedKeys rows ∧ UniqueKeys rows :=
  (Proofs.Formats.Sqlite.Integrity.Clustered.order_iff ..).trans (Schema.Clustered.strict_iff rows)

theorem quick_empty (table : String) (rows : List Schema.Clustered.Row) :
    Report.project .quick (trace table rows) = [] :=
  Proofs.Formats.Sqlite.Integrity.Clustered.quick_empty ..

/-- Zero-based adjacent pair, one-based ordinal of its second row. -/
theorem trace_at (table : String) (rows : List Schema.Clustered.Row) (i : Nat) :
    Report.Issue.primaryOrder table (2 + i) ∈ trace table rows ↔
      ∃ prev curr, (rows.map Schema.Clustered.Row.key)[i]? = some prev ∧
        (rows.map Schema.Clustered.Row.key)[i+1]? = some curr ∧ ¬prev < curr :=
  Proofs.Formats.Sqlite.Integrity.Clustered.order_at ..

/-- The trace contains only this owner's failures, in strictly increasing ordinal order. -/
theorem trace_schedule (table : String) (rows : List Schema.Clustered.Row) :
    ∃ ks : List Nat, ks.Pairwise (· < ·) ∧ (∀ k ∈ ks, 2 ≤ k) ∧
      trace table rows = ks.map (Report.Issue.primaryOrder table) :=
  Proofs.Formats.Sqlite.Integrity.Clustered.order_schedule ..

/-- At most one issue per adjacent pair of assembled records. -/
theorem trace_bound (b : Binding s) {rows : List Schema.Clustered.Row} (h : b.rows? = some rows) :
    (trace b.names.owner rows).length ≤ b.tree.assembly.entries.length - 1 := by
  simpa [trace, (b.rows_iff rows).mp h |>.length_eq] using
    Proofs.Formats.Sqlite.Integrity.Clustered.order_bound b.names.owner 2 (rows.map Schema.Clustered.Row.key)

/-- Reuse already projected rows with their same-binding witness. -/
theorem check_projected (b : Binding s) {rows : List Schema.Clustered.Row}
    (h : b.rows? = some rows) (p : Profile) (n : Report.Budget) :
    check b p n = .ok (Report.observe p n (trace b.names.owner rows)) := by
  simp [check, inspect, h, Except.map]

theorem check_pass_iff (b : Binding s) (p : Profile) (n : Report.Budget) :
    check b p n = .ok ⟨[], 0⟩ ↔ Valid b p :=
  Proofs.Formats.Sqlite.Integrity.Clustered.check_pass_iff b p n

theorem full_iff (b : Binding s) {rows : List Schema.Clustered.Row}
    (h : b.rows? = some rows) (n : Report.Budget) :
    check b .full n = .ok ⟨[], 0⟩ ↔ OrderedKeys rows ∧ UniqueKeys rows := by
  simp [check_pass_iff, Valid, h]

theorem check_eq_run {b : Binding s} (hr : WholeImage.read file limits = .ok s)
    (hb : Schema.Clustered.bind s = .ok b) (p : Profile) (n : Report.Budget) :
    check b p n = run file p n limits := by simp [run, hr, hb]

theorem pass_iff (file : Bytes) (p : Profile) (n : Report.Budget) (limits : BTree.Wire.Tree.Limits) :
    run file p n limits = .ok ⟨[], 0⟩ ↔
      ∃ s, WholeImage.read file limits = .ok s ∧
        ∃ b, Schema.Clustered.bind s = .ok b ∧ Valid b p :=
  Proofs.Formats.Sqlite.Integrity.Clustered.pass_iff file p n limits

theorem full_implies_quick (m n : Report.Budget) (h : run file .full m limits = .ok ⟨[], 0⟩) :
    run file .quick n limits = .ok ⟨[], 0⟩ := by
  obtain ⟨s, hs, b, hb, rs, hr, _⟩ := (pass_iff ..).mp h
  exact (pass_iff ..).mpr ⟨s, hs, b, hb, rs, hr, by simp⟩

theorem physical_stop {e : WholeImage.Stop} (h : WholeImage.read file limits = .error e)
    (p : Profile) (n : Report.Budget) : run file p n limits = .error (.physical e) := by
  simp [run, h]

theorem declaration_stop {e : Schema.Clustered.Refusal} (hr : WholeImage.read file limits = .ok s)
    (h : Schema.Clustered.bind s = .error e) (p : Profile) (n : Report.Budget) :
    run file p n limits = .error (.declaration e) := by simp [run, hr, h]

theorem projection_stop (b : Binding s) (h : b.rows? = none) (p : Profile) (n : Report.Budget) :
    check b p n = .error .projection := by simp [check, inspect, h, Except.map]

theorem recover (b : Binding s) (p : Profile) (n : Report.Budget) :
    check b p n = (check b .full .unlimited).map (fun v => Report.observe p n v.issues) := by
  unfold check
  cases inspect b <;> rfl

/-- Fixed bytes and reader limits. This equality includes every producer stop. -/
theorem run_recover (file : Bytes) (limits : BTree.Wire.Tree.Limits) (p : Profile) (n : Report.Budget) :
    run file p n limits =
      (run file .full .unlimited limits).map (fun v => Report.observe p n v.issues) := by
  unfold run
  split <;> first | rfl | (split <;> first | rfl | exact recover ..)

/-- Within one profile, capping cannot change the total or hide a stop. -/
theorem limited_eq_cap (file : Bytes) (limits : BTree.Wire.Tree.Limits) (p : Profile) (n : Nat) :
    run file p (.limited n) limits =
      (run file p .unlimited limits).map (Report.View.cap (Report.effective n)) := by
  rw [run_recover file limits p (.limited n), run_recover file limits p .unlimited]
  cases run file .full .unlimited limits <;> rfl

theorem unlimited_refines {p : Profile} {v : Report.View}
    (h : run file p .unlimited limits = .ok v) (n : Nat) :
    ∃ w, run file p (.limited n) limits = .ok w ∧ v.Refines w := by
  rw [limited_eq_cap, h]
  exact ⟨_, rfl, rfl, List.take_prefix _ _⟩

theorem recap (b : Binding s) (p : Profile) {m n : Nat} (h : Report.effective m ≤ Report.effective n) :
    (check b p (.limited n)).map (Report.View.cap (Report.effective m)) = check b p (.limited m) := by
  unfold check
  cases inspect b <;> simp [Except.map, Report.recap p _ h]

end Silmaril.Formats.Sqlite.Integrity.Clustered
