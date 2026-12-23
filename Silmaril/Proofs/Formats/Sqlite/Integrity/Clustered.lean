module
public import Silmaril.Formats.Sqlite.Integrity.Clustered.Defs
import Silmaril.Formats.Sqlite.Schema.Clustered.Thms
import Mathlib.Data.List.Pairwise

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Clustered
open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Clustered

theorem order_iff (table : String) (n : Nat) (keys : List Key) :
    orderIssues table n keys = [] ↔ keys.Pairwise (· < ·) := by
  induction keys generalizing n with
  | nil => simp [orderIssues]
  | cons prev rest ih =>
    cases rest with
    | nil => simp [orderIssues]
    | cons curr rest =>
      rw [orderIssues, List.pairwise_cons_cons_iff_of_trans]
      by_cases h : prev < curr <;> simp [h, ih]

theorem quick_empty (table : String) (n : Nat) (keys : List Key) :
    Report.project .quick (orderIssues table n keys) = [] := by
  induction keys generalizing n with
  | nil => rfl
  | cons prev rest ih =>
    cases rest with
    | nil => rfl
    | cons curr rest =>
      rw [orderIssues]
      split
      · exact ih _
      · exact ih _

theorem order_bound (table : String) (n : Nat) (keys : List Key) :
    (orderIssues table n keys).length ≤ keys.length - 1 := by
  induction keys generalizing n with
  | nil => simp [orderIssues]
  | cons prev rest ih =>
    cases rest with
    | nil => simp [orderIssues]
    | cons curr rest =>
      have h := ih (n + 1)
      rw [orderIssues]
      split <;> simp only [List.length_cons] at * <;> omega

theorem order_schedule (table : String) (n : Nat) (keys : List Key) :
    ∃ ks : List Nat, ks.Pairwise (· < ·) ∧ (∀ k ∈ ks, n ≤ k) ∧
      orderIssues table n keys = ks.map (Report.Issue.primaryOrder table) := by
  induction keys generalizing n with
  | nil => exact ⟨[], by simp, by simp, rfl⟩
  | cons prev rest ih =>
    cases rest with
    | nil => exact ⟨[], by simp, by simp, rfl⟩
    | cons curr rest =>
      obtain ⟨ks, hs, lo, eq⟩ := ih (n + 1)
      have weak : ∀ k ∈ ks, n ≤ k := fun k hk => Nat.le_trans (by omega) (lo k hk)
      rw [orderIssues, eq]
      split
      · exact ⟨ks, hs, weak, rfl⟩
      · exact ⟨n :: ks, List.pairwise_cons.mpr ⟨lo, hs⟩, by simpa using weak, rfl⟩

private theorem lower (table : String) (n : Nat) (keys : List Key) (k : Nat)
    (h : Report.Issue.primaryOrder table k ∈ orderIssues table n keys) : n ≤ k := by
  obtain ⟨ks, _, lo, eq⟩ := order_schedule table n keys
  apply lo k
  simpa [eq] using h

theorem order_at (table : String) (n i : Nat) (keys : List Key) :
    Report.Issue.primaryOrder table (n + i) ∈ orderIssues table n keys ↔
      ∃ prev curr, keys[i]? = some prev ∧ keys[i+1]? = some curr ∧ ¬prev < curr := by
  induction keys generalizing n i with
  | nil => simp [orderIssues]
  | cons x xs ih =>
    cases xs with
    | nil => simp [orderIssues]
    | cons y ys =>
      rw [orderIssues]
      cases i with
      | zero =>
        have hn : Report.Issue.primaryOrder table n ∉ orderIssues table (n + 1) (y :: ys) := by
          intro h
          have := lower _ _ _ _ h
          omega
        by_cases h : x < y <;> simp [h, hn]
        exact le_of_not_gt h
      | succ i =>
        have hs : n + (i + 1) = (n + 1) + i := by omega
        have hn : n + 1 + i ≠ n := by omega
        by_cases h : x < y <;> simp [h, hs, hn, ih]

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : WholeImage.Snapshot file limits}

theorem check_pass_iff (b : Schema.Clustered.Binding s) (p : Profile) (n : Report.Budget) :
    Clustered.check b p n = .ok ⟨[], 0⟩ ↔ Valid b p := by
  unfold Clustered.check inspect Valid
  cases b.rows? with
  | none => simp [Except.map]
  | some rows =>
    have empty (xs : List Report.Issue) :
        Report.observe p n xs = ⟨[], 0⟩ ↔ Report.project p xs = [] := by
      cases n <;> simp [Report.observe, Report.View.cap, Nat.ne_of_gt (Report.effective_pos _)]
    simp only [Except.map, Except.ok.injEq, empty, Option.some.injEq, exists_eq_left']
    cases p with
    | quick => simp [trace, quick_empty]
    | full => simp [Report.project, trace, order_iff, Schema.Clustered.strict_iff]

theorem pass_iff (file : Bytes) (p : Profile) (n : Report.Budget) (limits : BTree.Wire.Tree.Limits) :
    run file p n limits = .ok ⟨[], 0⟩ ↔
      ∃ s, WholeImage.read file limits = .ok s ∧
        ∃ b, Schema.Clustered.bind s = .ok b ∧ Valid b p := by
  unfold run
  cases WholeImage.read file limits with
  | error e => simp
  | ok s =>
    simp only [Except.ok.injEq, exists_eq_left']
    cases Schema.Clustered.bind s with
    | error e => simp
    | ok b => simpa using check_pass_iff b p n

end Silmaril.Proofs.Formats.Sqlite.Integrity.Clustered
