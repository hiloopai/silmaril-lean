module
public import Silmaril.Formats.Sqlite.Integrity.Report.Run
import Silmaril.Proofs.Formats.Sqlite.Integrity.Report

/-! Order on atomic observations, recovery from a full scan and whole-file
soundness relative to the supplied schema. -/
public section
namespace Silmaril.Formats.Sqlite.Integrity.Report

variable (p : Profile) (xs : List Issue)

theorem missing_iff (t : TableDef) (idx : IndexData) (row : Row) (k : Nat)
    (key : Key) (h : expectedEntry idx.spec.columns row = some key) :
    Issue.missing idx.spec.name k ∈ indexIssues t idx row k ↔ key ∉ idx.entries :=
  Proofs.Formats.Sqlite.Integrity.Report.missing_iff t idx row k key h

theorem indexIssues_bound (t : TableDef) (idx : IndexData) (row : Row) (k : Nat) :
    (indexIssues t idx row k).length ≤ 1 ∧ project .quick (indexIssues t idx row k) = [] :=
  Proofs.Formats.Sqlite.Integrity.Report.indexIssues_bound t idx row k

theorem effective_pos (n : Nat) : 0 < effective n := by
  unfold effective defaultLimit
  split <;> omega

theorem project_empty : project p xs = [] ↔ Clean p xs :=
  Proofs.Formats.Sqlite.Integrity.Report.project_empty p xs

theorem quick_sublist : (project .quick xs).Sublist (project .full xs) :=
  List.filter_sublist

theorem View.Refines.refl (v : View) : v.Refines v := ⟨rfl, List.prefix_rfl⟩

theorem View.Refines.trans {a b c : View} (h : a.Refines b) (k : b.Refines c) :
    a.Refines c := ⟨k.1.trans h.1, k.2.trans h.2⟩

theorem View.Refines.antisymm {a b : View} (h : a.Refines b) (k : b.Refines a) : a = b := by
  have same := k.2.eq_of_length (Nat.le_antisymm k.2.length_le h.2.length_le)
  cases a; cases b; exact View.mk.injEq .. |>.mpr ⟨same, k.1⟩

theorem unlimited_refines (n : Nat) :
    (observe p .unlimited xs).Refines (observe p (.limited n) xs) :=
  ⟨rfl, List.take_prefix _ _⟩

theorem larger_refines {m n : Nat} (h : effective m ≤ effective n) :
    (observe p (.limited n) xs).Refines (observe p (.limited m) xs) :=
  ⟨rfl, List.take_prefix_take_left h⟩

theorem recap {m n : Nat} (h : effective m ≤ effective n) :
    (observe p (.limited n) xs).cap (effective m) = observe p (.limited m) xs := by
  simp [observe, View.cap, List.take_take, min_eq_left h]

theorem saturates {n : Nat} (h : (project p xs).length ≤ effective n) :
    observe p (.limited n) xs = observe p .unlimited xs := by
  simp [observe, View.cap, List.take_of_length_le h]

theorem truncated_iff (n : Nat) :
    (observe p (.limited n) xs).truncated = true ↔ effective n < (project p xs).length := by
  simp [observe, View.cap, View.truncated]

theorem visible_empty_iff (b : Budget) : (observe p b xs).issues = [] ↔ Clean p xs := by
  rw [← project_empty]
  cases b <;> simp [observe, View.cap, Nat.ne_of_gt (effective_pos _)]

/-- A complete full observation determines every profile and limit, including
any refusal. Scope and resource allowance stay fixed. -/
theorem recover (schema : Schema) (file : Bytes) (req : Request) (allowance : Option Nat) :
    run schema file p req allowance =
      (run schema file .full ⟨req.table, .unlimited⟩ allowance).map
        (fun v => observe p req.budget v.issues) :=
  Proofs.Formats.Sqlite.Integrity.Report.recover schema file p req allowance

theorem passed_iff (schema : Schema) (file : Bytes) (req : Request) :
    Passed (run schema file p req) ↔ Spec schema file req.table p :=
  Proofs.Formats.Sqlite.Integrity.Report.passed_iff schema file p req

theorem full_implies_quick {schema : Schema} {file : Bytes} {scope : Option String}
    (h : Spec schema file scope .full) : Spec schema file scope .quick := by
  obtain ⟨trace, ht, hc⟩ := h
  exact ⟨trace, ht, fun i hi => ⟨rfl, (hc i hi).2⟩⟩

theorem full_pass_implies_quick (schema : Schema) (file : Bytes) (scope : Option String)
    (full quick : Budget) (h : Passed (run schema file .full ⟨scope, full⟩)) :
    Passed (run schema file .quick ⟨scope, quick⟩) :=
  (passed_iff .quick schema file _).mpr
    (full_implies_quick ((passed_iff .full schema file ⟨scope, full⟩).mp h))

theorem whole_sound {schema : Schema} {file : Bytes} (h : Spec schema file none p) :
    WholeSpec schema file p :=
  Proofs.Formats.Sqlite.Integrity.Report.whole_sound h

theorem exhausted (schema : Schema) (file : Bytes) (req : Request) {k : Nat}
    (h : k < file.length) : run schema file p req (some k) = .error (.exhausted file.length) := by
  simp [run, unlimited, h, Except.map]

theorem enough (schema : Schema) (file : Bytes) (req : Request) {k : Nat}
    (h : file.length ≤ k) : run schema file p req (some k) = run schema file p req := by
  simp [run, unlimited, Nat.not_lt.mpr h]

theorem stop_ne_pass (e : Stop) : ¬ Passed (.error e) := by simp [Passed]

theorem passed_with_allowance (schema : Schema) (file : Bytes) (req : Request) (k : Nat) :
    Passed (run schema file p req (some k)) ↔ file.length ≤ k ∧ Spec schema file req.table p := by
  by_cases h : file.length ≤ k
  · simp [h, enough p schema file req h, passed_iff]
  · simp [h, exhausted p schema file req (Nat.lt_of_not_ge h), stop_ne_pass]

/-- The mixed fixture in the native suite realizes this sequence. -/
theorem quick_not_prefix :
    let trace := [Issue.missing "ix" 1, Issue.check "m" 2]
    ¬ (project .quick trace <+: trace) ∧
      (observe .quick (.limited 1) trace).issues ≠
        project .quick (observe .full (.limited 1) trace).issues := by decide

/-- Even the exact full total plus a finite full prefix can lose information
needed to recover the quick verdict. -/
theorem limited_full_loses_quick :
    let a := [Issue.missing "ix" 1, Issue.check "m" 2]
    let b := [Issue.missing "ix" 1, Issue.missing "ix" 2]
    observe .full (.limited 1) a = observe .full (.limited 1) b ∧
      observe .quick (.limited 1) a ≠ observe .quick (.limited 1) b := by decide

theorem quick_clean_full_dirty :
    Clean .quick [.duplicate "ix" 1] ∧ ¬Clean .full [.duplicate "ix" 1] := by
  simp [← project_empty, project, Issue.shared]

theorem raw_zero_not_le_one :
    ¬ (observe .full (.limited 1) [.check "m" 1, .check "m" 2]).Refines
      (observe .full (.limited 0) [.check "m" 1, .check "m" 2]) := by
  unfold View.Refines
  decide

end Silmaril.Formats.Sqlite.Integrity.Report
