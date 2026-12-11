module

public import Silmaril.X86.Intrinsics.AMX.Defs

public section

namespace Silmaril.Proofs.X86.Intrinsics.AMX

open Silmaril.X86.Intrinsics.AMX

theorem intCell_sum (sa sb : Numeric.Signedness) (d : Word) (xs : List (Word × Word)) :
    intCell sa sb d xs = d + BitVec.ofInt 32 (xs.map (groupSum sa sb)).sum := by
  unfold intCell
  induction xs generalizing d with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, BitVec.ofInt_add, BitVec.add_assoc]

theorem split (fmt : Input) (xs : List (Word × Word)) (a b : Word) :
    xs.foldl (stepPair fmt) (a, b) =
      (xs.foldl (step fmt 0) a, xs.foldl (step fmt 1) b) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, stepPair, ih]

end Silmaril.Proofs.X86.Intrinsics.AMX
