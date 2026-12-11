module
public import Silmaril.Formats.Sqlite.Integrity.TreeOrder.Debit.Defs
public import Silmaril.Formats.Sqlite.Integrity.TreeOrder.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.TreeOrder.Debit
open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.TreeOrder Silmaril.Formats.Sqlite.Integrity.TreeOrder.Debit
open LeafOrder (Batch Inversion)
variable {α β : Type} (emit : α → Option β)

theorem paid (xs : List α) (n : Nat) :
    (cut emit n xs).filterMap emit = (xs.filterMap emit).take n := by
  induction xs generalizing n with
  | nil => cases n <;> simp [cut]
  | cons x xs ih =>
    cases n with
    | zero => simp [cut]
    | succ n => cases h : emit x <;> simp [cut, h, ih]

theorem cut_prefix (xs : List α) (n : Nat) : cut emit n xs <+: xs := by
  induction xs generalizing n with
  | nil => cases n <;> simp [cut]
  | cons x xs ih => cases n <;> simp [cut, ih]

theorem recut (xs : List α) {n m : Nat} (h : m ≤ n) :
    cut emit m (cut emit n xs) = cut emit m xs := by
  induction xs generalizing n m with
  | nil => cases n <;> cases m <;> simp [cut]
  | cons x xs ih =>
    cases m with
    | zero => simp [cut]
    | succ m =>
      cases n with
      | zero => omega
      | succ n => cases e : emit x <;> simp [cut, e, ih h, ih (Nat.le_of_succ_le_succ h)]

theorem complete (xs : List α) (n : Nat) (h : (xs.filterMap emit).length < n) :
    cut emit n xs = xs := by
  induction xs generalizing n with
  | nil => cases n <;> simp [cut]
  | cons x xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases e : emit x <;> simp [e] at h <;> simp [cut, e, ih _ h]

theorem neighbors_paid (root : Nat) (b : Run) :
    (neighbors root b).filterMap Step.issue? = b.issues root := by
  unfold neighbors Run.issues LeafOrder.inversions
  rw [List.filterMap_filterMap, List.map_filterMap]
  apply List.filterMap_congr
  intro j _
  simp only [neighbor?, LeafOrder.atCell]
  cases b.ids.toArray[j]? <;> cases b.ids.toArray[j + 1]? <;> simp [Step.issue?, guard]
  split <;> simp_all
  rename_i h
  simp [not_le_of_gt h]

theorem boundary_agreement (root : Nat) (vs : List Visit) {first : Int} {issues : List Inversion}
    (h : boundaries? root vs = some (first, issues)) :
    (steps root vs).1 = first ∧ (steps root vs).2.filterMap Step.issue? = issues := by
  induction vs generalizing first issues with
  | nil => simpa [boundaries?, steps] using h
  | cons v vs ih =>
    cases hr : boundaries? root vs with
    | none => simp [boundaries?, hr] at h
    | some pair =>
      obtain ⟨bound, prev⟩ := pair
      obtain ⟨hb, hp⟩ := ih hr
      cases v <;> simp [boundaries?, hr, guard, Option.bind_eq_some_iff] at h
      all_goals
        obtain ⟨ok, rfl, rfl⟩ := h
        simp [steps, hb, hp, Step.issue?, ok, neighbors_paid]

theorem projection (xs : List Step) (logical : List Report.Issue) (p : Profile) (m : Report.Budget) :
    group xs logical p m = (Batch.mk (xs.filterMap Step.issue?) logical).observe p m := by
  cases m with
  | unlimited => rfl
  | limited n =>
    simp only [group, visited, paid, List.length_take, Batch.observe, Batch.cap]
    congr 2
    omega

private theorem follows_append (a c : Int) (xs ys : List Step) :
    Follows a (xs ++ ys) c ↔ ∃ b, Follows a xs b ∧ Follows b ys c := by
  induction xs generalizing a with
  | nil => simp [Follows]
  | cons x xs ih => simp [Follows, ih, and_assoc, exists_and_left]

private theorem neighbor_chain (root page : Nat) (ids : Array Int64) (n : Nat) (h : n < ids.size) :
    Follows ids[n].toInt ((List.range n).reverse.filterMap (neighbor? root page ids))
      (ids[0]'(by omega)).toInt := by
  induction n with
  | zero => simp [Follows]
  | succ n ih =>
    have h' : n < ids.size := by omega
    have eq : neighbor? root page ids n = some ⟨⟨root, n, ids[n], page⟩, ids[n+1].toInt, .neighbor⟩ := by
      simp [neighbor?, h, h']
    simpa [List.range_succ, eq, Follows] using ih h'

private theorem run_chain (root : Nat) (b : Run) :
    Follows b.last.toInt (neighbors root b) b.first.toInt := by
  have h := neighbor_chain root b.page b.ids.toArray (b.ids.toArray.size - 1) (by simp [Run.ids])
  simpa [neighbors, Run.last, List.getLast_eq_getElem, Run.ids] using h

theorem chained (root : Nat) (vs : List Visit) :
    Follows Tree.largestInt64 (steps root vs).2 (steps root vs).1 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases v <;> simp only [steps, follows_append]
    all_goals exact ⟨_, ih, by simp [Follows, run_chain]⟩

theorem frontier (root : Nat) (vs : List Visit) (m : Report.Budget) :
    let all := steps root vs
    let seen := visited m all.2
    ∃ key rest, seen ++ rest = all.2 ∧ Follows Tree.largestInt64 seen key ∧ Follows key rest all.1 := by
  dsimp only
  have hp : visited m (steps root vs).2 <+: (steps root vs).2 := by
    cases m <;> simp [visited, cut_prefix]
  obtain ⟨rest, hr⟩ := hp
  have hc := chained root vs
  rw [← hr, follows_append] at hc
  obtain ⟨key, chain⟩ := hc
  exact ⟨key, rest, hr, chain⟩

end Silmaril.Proofs.Formats.Sqlite.Integrity.TreeOrder.Debit
