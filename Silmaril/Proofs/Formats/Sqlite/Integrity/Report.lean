module
import Mathlib.Data.List.TakeWhile
public import Silmaril.Formats.Sqlite.Integrity.Report.Run
import Silmaril.Formats.Sqlite.Integrity.Check.Thms
import Silmaril.Formats.Sqlite.Integrity.Integrated.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Report
open Silmaril.Formats Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Report

variable {schema : Schema} {file : Bytes} {p : Profile}

theorem missing_iff (t : TableDef) (idx : IndexData) (row : Row) (k : Nat)
    (key : Key) (h : expectedEntry idx.spec.columns row = some key) :
    Issue.missing idx.spec.name k ∈ indexIssues t idx row k ↔ key ∉ idx.entries := by
  have hdrop : idx.entries.dropWhile (fun actual => some actual != some key) = [] ↔
      key ∉ idx.entries := by
    simp [List.dropWhile_eq_nil_iff]
    exact ⟨fun f mem => f key mem rfl, fun f x mem eq => f (eq ▸ mem)⟩
  rw [← hdrop]
  simp only [indexIssues, h]
  cases idx.entries.dropWhile (fun actual => some actual != some key) with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons next tail => simp only; split <;> simp_all

theorem indexIssues_bound (t : TableDef) (idx : IndexData) (row : Row) (k : Nat) :
    (indexIssues t idx row k).length ≤ 1 ∧ project .quick (indexIssues t idx row k) = [] := by
  unfold indexIssues
  dsimp only
  split
  · simp [project, Issue.shared]
  · split <;> simp [project, Issue.shared]
  · simp [project]


theorem project_empty (p : Profile) (xs : List Issue) : project p xs = [] ↔ Clean p xs := by
  cases p with
  | quick => simp [project, Clean, List.filter_eq_nil_iff]
  | full =>
    cases xs with
    | nil => simp [project, Clean]
    | cons x xs => simp [project, Clean]; exact ⟨x, fun h => (h rfl).elim⟩

theorem observe_pass (p : Profile) (b : Budget) (xs : List Issue) :
    observe p b xs = ⟨[], 0⟩ ↔ Clean p xs := by
  rw [← project_empty]
  cases b <;> simp [observe, View.cap]
  exact Or.inr

theorem passed_iff (schema : Schema) (file : Bytes) (p : Profile) (req : Request) :
    Passed (run schema file p req) ↔ Spec schema file req.table p := by
  unfold Passed run Spec
  cases unlimited schema file req.table <;> simp [Except.map, observe_pass]

theorem recover (schema : Schema) (file : Bytes) (p : Profile) (req : Request)
    (allowance : Option Nat) :
    run schema file p req allowance =
      (run schema file .full ⟨req.table, .unlimited⟩ allowance).map
        (fun v => observe p req.budget v.issues) := by
  unfold run
  cases unlimited schema file req.table allowance <;> rfl

theorem accepts_sound (s : Source schema file) (h : s.accepts p = true) :
    WholeSpec schema file p := by
  cases s with
  | leaf db frame hr =>
    left
    exact ⟨db, hr, (check_pass_iff p {} schema.interp db).mp (of_decide_eq_true h)⟩
  | trees e he =>
    right
    apply (Integrated.check_pass_iff p schema.interp file).mp
    simp only [Source.accepts, Option.isNone_iff_eq_none] at h
    simp [Integrated.check, he, h]

theorem whole_sound (h : Spec schema file none p) : WholeSpec schema file p := by
  obtain ⟨xs, hx, hc⟩ := h
  have hempty := (project_empty p xs).mpr hc
  simp only [unlimited, Option.any_none, Bool.false_eq_true, ↓reduceIte] at hx
  split at hx
  · contradiction
  next s _ =>
    split at hx
    · contradiction
    next ys _ =>
      unfold Source.audit at hx
      split at hx
      next valid =>
        cases Except.ok.inj hx
        apply accepts_sound s
        cases p with
        | quick => simp [hempty] at valid; exact valid.1
        | full =>
          change xs = [] at hempty
          simp [hempty, project] at valid
          exact valid.2
      · contradiction

end Silmaril.Proofs.Formats.Sqlite.Integrity.Report
