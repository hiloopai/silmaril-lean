module

public import Silmaril.Languages.Starlark.Lists.Iteration.Defs
import Init.Data.List.OfFn

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.Comparison.Range

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.RangeValue
open Silmaril.Languages.Starlark.Lists.Iteration (Cursor)

theorem sequenceEquals_iff (left right : RangeValue) : left.sequenceEquals right = true ↔ left.SameSequence right := by
  simp only [sequenceEquals, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, SameSequence]
  constructor
  · rintro ⟨len, zero | ⟨first, one | stride⟩⟩
    · exact ⟨len, fun i hi => by omega⟩
    · refine ⟨len, fun i hi => ?_⟩
      have : i = 0 := by omega
      simp [this, atOffset, first]
    · exact ⟨len, fun _ _ => by rw [atOffset, atOffset, first, stride]⟩
  · rintro ⟨len, points⟩
    refine ⟨len, ?_⟩
    by_cases zero : left.length = 0
    · exact Or.inl zero
    have first : left.start = right.start := by
      simpa [atOffset] using points 0 (by omega)
    refine Or.inr ⟨first, ?_⟩
    by_cases one : left.length = 1
    · exact Or.inl one
    have second : left.start + left.step = right.start + right.step := by
      simpa [atOffset] using points 1 (by omega)
    exact Or.inr (by omega)

private theorem collectGo_range (start step : Int) (count : Nat) (reversed : List Value) :
    Cursor.collect.go (.range start step count) reversed =
      reversed.reverse ++ List.ofFn (fun i : Fin count => .scalar (.int (start + (i.val : Int) * step))) := by
  induction count generalizing start reversed with
  | zero => rw [Cursor.collect.go.eq_def]; simp [Cursor.advance]
  | succ n ih =>
    rw [Cursor.collect.go.eq_def]
    simp only [Cursor.advance]
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append, List.ofFn_succ]
    simp only [Fin.val_zero, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
    apply congrArg (fun rest : List Value => reversed.reverse ++ Value.scalar (.int start) :: rest)
    apply congrArg List.ofFn
    funext i
    simp only [Fin.val_succ, Int.natCast_add_one, Int.add_mul, Int.one_mul]
    ac_rfl

private def elements (span : RangeValue) : List Value :=
  List.ofFn fun i : Fin span.length => .scalar (.int (span.atOffset i.val))

private theorem collect_eq (span : RangeValue) : (Cursor.ofRange span).collect = elements span := by
  simpa [Cursor.ofRange, Cursor.collect, elements, atOffset] using collectGo_range span.start span.step span.length []

theorem sameSequence_iff_collect (left right : RangeValue) :
    left.SameSequence right ↔ (Cursor.ofRange left).collect = (Cursor.ofRange right).collect := by
  rw [collect_eq, collect_eq]
  constructor
  · rintro ⟨len, points⟩
    apply List.ext_getElem
    · simpa [elements] using len
    · intro i hi _
      simp only [elements, List.getElem_ofFn]
      rw [points i (by simpa [elements] using hi)]
  · intro equal
    have len : left.length = right.length := by simpa [elements] using congrArg List.length equal
    refine ⟨len, fun i hi => ?_⟩
    have hj : i < right.length := by omega
    have atIndex := congrArg (fun values : List Value => values[i]?) equal
    simpa [elements, List.getElem?_eq_getElem, hi, hj] using atIndex

end Silmaril.Proofs.Languages.Starlark.Lists.Comparison.Range
