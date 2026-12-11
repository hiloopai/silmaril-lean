module
public import Silmaril.Formats.Sqlite.Integrity.TreeOrder.Debit.Defs
public import Silmaril.Formats.Sqlite.Integrity.TreeOrder.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.TreeOrder.Debit

public section
namespace Silmaril.Formats.Sqlite.Integrity.TreeOrder.Debit
open LeafOrder (Batch Inversion)
variable {α β : Type} (emit : α → Option β)

/-- For a fixed comparison stream, debit during production and take after
production select exactly the same ordered issues. -/
theorem paid (xs : List α) (n : Nat) :
    (cut emit n xs).filterMap emit = (xs.filterMap emit).take n :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.Debit.paid emit xs n

theorem cut_prefix (xs : List α) (n : Nat) : cut emit n xs <+: xs :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.Debit.cut_prefix emit xs n

theorem recut (xs : List α) {n m : Nat} (h : m ≤ n) :
    cut emit m (cut emit n xs) = cut emit m xs :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.Debit.recut emit xs h

theorem cut_mono (xs : List α) {n m : Nat} (h : m ≤ n) :
    cut emit m xs <+: cut emit n xs := by
  rw [← recut emit xs h]
  exact cut_prefix _ _ _

/-- Strict inequality matters. Equal budgets and issue totals can leave
silent checks unvisited. -/
theorem complete (xs : List α) (n : Nat) (h : (xs.filterMap emit).length < n) :
    cut emit n xs = xs :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.Debit.complete emit xs n h

/-- The last slot can pay the last issue without visiting the last step. -/
theorem equal_incomplete :
    let xs := [some 7, none]
    (xs.filterMap id).length = 1 ∧ cut id 1 xs ≠ xs := by decide

/-- At every comparison the new bound is the just-visited key. -/
theorem chained (root : Nat) (vs : List Visit) :
    Follows Tree.largestInt64 (steps root vs).2 (steps root vs).1 :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.Debit.chained root vs

/-- A bounded walk ends at a possibly different key from the complete
walk. The remaining comparisons start from exactly that frontier. -/
theorem frontier (root : Nat) (vs : List Visit) (m : Report.Budget) :
    let all := steps root vs
    let seen := visited m all.2
    ∃ key rest, seen ++ rest = all.2 ∧ Follows Tree.largestInt64 seen key ∧ Follows key rest all.1 :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.Debit.frontier root vs m

/-- Preserve the original boundary producer whenever it completes. -/
theorem boundary_agreement (root : Nat) (vs : List Visit) {first : Int} {issues : List Inversion}
    (h : boundaries? root vs = some (first, issues)) :
    (steps root vs).1 = first ∧ (steps root vs).2.filterMap Step.issue? = issues :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.Debit.boundary_agreement root vs h

/-- One debit for each physical issue, irrespective of SQL grouping. -/
theorem projection (xs : List Step) (logical : List Report.Issue) (p : Profile) (m : Report.Budget) :
    group xs logical p m = (Batch.mk (xs.filterMap Step.issue?) logical).observe p m :=
  Proofs.Formats.Sqlite.Integrity.TreeOrder.Debit.projection xs logical p m

/-- The physical prefix forms one row when nonempty. The remaining
budget counts issues, including those inside that row. -/
theorem render (xs : List Step) (logical : List Report.Issue) (p : Profile) (n : Nat) :
    let m := Report.effective n
    let ps := xs.filterMap Step.issue?
    (group xs logical p (.limited n)).render = LeafOrder.physicalRows (ps.take m) ++
      ((Report.project p logical).map Report.Issue.message).take (m - ps.length) := by
  rw [projection, LeafOrder.limited, LeafOrder.cap_render]
  rfl

theorem logical_after (xs : List Step) (logical : List Report.Issue) (p : Profile) (n : Nat)
    (h : (group xs logical p (.limited n)).logical ≠ []) :
    visited (.limited n) xs = xs := by
  apply complete
  by_contra hn
  simp [projection, Batch.observe, Batch.cap, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hn)] at h

theorem recover (xs : List Step) (logical : List Report.Issue) (p : Profile) (m : Report.Budget) :
    (group xs logical .full .unlimited).observe p m = group xs logical p m := by
  rw [projection, projection, LeafOrder.recover]

/-- Exact prefix on tagged issues in one mode, before conversion to SQL rows. -/
theorem atoms_mono (xs : List Step) (logical : List Report.Issue) (p : Profile) {a b : Nat}
    (h : Report.effective a ≤ Report.effective b) :
    (group xs logical p (.limited a)).atoms =
      (group xs logical p (.limited b)).atoms.take (Report.effective a) := by
  rw [projection, projection, ← LeafOrder.recap _ p h, LeafOrder.cap_atoms]

/-- Only an existing observation supplies a checked logical tail. -/
theorem observed {file : Bytes} {k : Nat} {l : BTree.Wire.Tree.Limits}
    (x : Observation file k l) (p : Profile) (m : Report.Budget) :
    group (steps x.tree.root x.path.visits).2 x.batch.logical p m = x.batch.observe p m := by
  obtain ⟨first, h⟩ := schedule_checked x
  rw [projection, (boundary_agreement _ _ h).2]

end Silmaril.Formats.Sqlite.Integrity.TreeOrder.Debit
