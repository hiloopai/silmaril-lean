module

public import Silmaril.Languages.Python.Core.Text.Rsplit.Defs

public section
namespace Silmaril.Proofs.Languages.Python.Core.Text.Rsplit

open Silmaril.Languages.Python.Core
open Text.Rsplit

theorem rightmost (source separator : Text) (offset : Nat)
    (found : ((List.range (source.points.length + 1 - separator.points.length)).reverse.find?
      (fun i => (source.points.drop i).take separator.points.length == separator.points)) = some offset) :
    (source.points.drop offset).take separator.points.length = separator.points ∧
    ∀ later, offset < later → later + separator.points.length ≤ source.points.length →
      (source.points.drop later).take separator.points.length ≠ separator.points := by
  let bound := source.points.length + 1 - separator.points.length
  let offsets := (List.range bound).reverse
  obtain ⟨hit, i, hi, position, first⟩ := List.find?_eq_some_iff_getElem.mp found
  have size : offsets.length = bound := by simp [offsets]
  have entry (j : Nat) (hj : j < offsets.length) : offsets[j] = bound - 1 - j := by
    simp [offsets, List.getElem_reverse]
  change i < offsets.length at hi
  change offsets[i] = offset at position
  rw [entry i hi] at position
  refine ⟨eq_of_beq hit, ?_⟩
  intro later after eligible matching
  let j := bound - 1 - later
  have hj : j < i := by dsimp [j, bound] at *; omega
  have index : offsets[j]'(Nat.lt_trans hj hi) = later := by
    rw [entry]
    dsimp [j, bound] at *
    omega
  have no := first j hj
  change (!( (source.points.drop offsets[j]).take separator.points.length == separator.points)) = true at no
  simp [index, matching] at no

private theorem partition_witness (source separator left middle right : Text)
    (found : source.partition? separator true = some (left, middle, right))
    (nonempty : middle.points.isEmpty = false) :
    middle = separator ∧ left.points ++ separator.points ++ right.points = source.points := by
  unfold Text.partition? at found
  split at found
  · contradiction
  · dsimp only [Bool.true_eq, ↓reduceIte] at found
    split at found
    next offset hit =>
      obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj found
      have matched := List.find?_some hit
      change ((source.points.drop offset).take separator.points.length == separator.points) = true at matched
      have same := eq_of_beq matched
      refine ⟨rfl, ?_⟩
      change source.points.take offset ++ separator.points ++
        source.points.drop (offset + separator.points.length) = source.points
      calc
        _ = source.points.take offset ++ (source.points.drop offset).take separator.points.length ++
            source.points.drop (offset + separator.points.length) := by rw [same]
        _ = _ := by rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    next =>
      obtain ⟨_, rfl, _⟩ := Option.some.inj found
      contradiction

/-- Once the fuel covers the remaining points, extra fuel cannot change the
split. A successful step consumes a nonempty separator. -/
theorem collect_stable (separator : Text) (fuel extra : Nat) (source : Text) (suffix : List Text)
    (enough : source.points.length ≤ fuel) :
    collect separator (fuel + extra) source suffix = collect separator fuel source suffix := by
  induction fuel generalizing source suffix extra with
  | zero =>
    have empty : source.points = [] := List.length_eq_zero_iff.mp (by omega)
    cases extra with
    | zero => rfl
    | succ extra =>
      simp only [collect]
      split
      next left middle right found =>
        split
        · rfl
        next nonempty =>
          have ⟨same, parts⟩ := partition_witness _ _ _ _ _ found (Bool.eq_false_iff.mpr nonempty)
          have : separator.points = [] := by simpa [empty] using (List.append_eq_nil_iff.mp
            (List.append_eq_nil_iff.mp (parts.trans empty)).1).2
          simp [same, this] at nonempty
      next => rfl
  | succ fuel ih =>
    rw [show fuel + 1 + extra = (fuel + extra) + 1 by omega]
    simp only [collect]
    split
    next left middle right found =>
      split
      · rfl
      next nonempty =>
        have ⟨same, parts⟩ := partition_witness _ _ _ _ _ found (Bool.eq_false_iff.mpr nonempty)
        have sizes := congrArg List.length parts
        simp only [List.length_append] at sizes
        have positive : 0 < separator.points.length := by
          rw [← same]
          cases h : middle.points with
          | nil => simp [h] at nonempty
          | cons _ _ => simp
        exact ih extra left (right :: suffix) (by omega)
    next => rfl

theorem collect_length (separator : Text) (fuel : Nat) (source : Text) (suffix : List Text) :
    (collect separator fuel source suffix).length ≤ fuel + suffix.length + 1 := by
  induction fuel generalizing source suffix with
  | zero => simp [collect]
  | succ fuel ih =>
    unfold collect
    split
    next left middle right _ =>
      split
      · simp only [List.length_cons]; omega
      · have bound := ih left (right :: suffix)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using bound
    next => simp only [List.length_cons]; omega

private theorem restore_append (separator : Text) (head rest : List UInt32) (suffix : List Text) :
    restore separator (head ++ rest) suffix = head ++ restore separator rest suffix := by
  cases suffix <;> simp [restore, List.append_assoc]

theorem collect_restore (separator : Text) (fuel : Nat) (source : Text) (suffix : List Text) :
    ∃ head tail, collect separator fuel source suffix = head :: tail ∧
      restore separator head.points tail = restore separator source.points suffix := by
  induction fuel generalizing source suffix with
  | zero => exact ⟨_, _, rfl, rfl⟩
  | succ fuel ih =>
    unfold collect
    split
    next left middle right found =>
      split
      · exact ⟨_, _, rfl, rfl⟩
      next nonempty =>
        obtain ⟨head, tail, collected, rebuilt⟩ := ih left (right :: suffix)
        have pieces := (partition_witness _ _ _ _ _ found (Bool.eq_false_iff.mpr nonempty)).2
        refine ⟨head, tail, collected, rebuilt.trans ?_⟩
        rw [← pieces, restore_append]
        rfl
    next => exact ⟨_, _, rfl, rfl⟩

end Silmaril.Proofs.Languages.Python.Core.Text.Rsplit
