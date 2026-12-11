module

import Silmaril.Numeric.Expansion.Linear.Thms

/-! Four-bit nearest-even arithmetic. Includes the two counterexamples
from Shewchuk §2.4, Figure 10 and the discussion after Theorem 13.
-/

namespace Silmaril.Numeric.Expansion.Linear

open Silmaril.Numeric.Ieee754

private def fmt : Std.BinFormat := { prec := 4, emax := 9 }

private def rn? (q : ℚ) : Option ℚ :=
  let neg := decide (q < 0)
  let y := Std.signed neg (Precision.nearest fmt neg |q|)
  if |y| > fmt.maxFinite then none else some y

private def split? (q : ℚ) : Option (Pair ℚ) := do
  let h ← rn? q
  return ⟨h, ← rn? (q - h)⟩

private def bands : Bands ℚ where
  low q := (q.num.trailingZeros : ℤ) - q.den.log2
  high q := (q.num.natAbs.log2 : ℤ) + 1 - q.den.log2

private def candidate : Ops ℚ where
  val := id
  zero := 0
  twoSum x y := split? (x + y)
  twoProduct x y := split? (x * y)

private def toy := checked candidate bands

private def three := fastTwoSum? (fun x y => rn? (x + y)) (fun x y => rn? (x - y))

private def fast := (checked { candidate with twoSum := three } bands).twoSum

private theorem fast_exact : FastExact toy fast :=
  fun x y p _ h => checked_sumExact { candidate with twoSum := three } bands x y p h

-- Reversing the order can destroy the residual even when every round is finite.
example : three 32 1 = some ⟨32, 1⟩ := by decide +kernel
example : three 1 32 = some ⟨32, 0⟩ := by decide +kernel
example : call? toy three 1 32 = none := by decide +kernel
example : merge toy [1, -8] [-1, 4] = [1, -1, 4, -8] := by
  simp only [merge, List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel

-- Figure 10. Both inputs are nonadjacent. Two adjacent one-bit words survive.
private def left : List ℚ := [1/2, 30]
private def right : List ℚ := [1/2, 30, 128]
private def adjacent : List ℚ := [-1, -2, 192]

example : valid toy bands .nonadjacent left && valid toy bands .nonadjacent right := by
  decide +kernel
example : fastSum? toy fast bands left right = some adjacent := by
  simp only [fastSum?, fastSumRaw?, left, right, merge, List.cons_merge_cons,
    List.nil_merge, List.merge_right]
  decide +kernel
example : valid toy bands .nonadjacent adjacent = false := by decide +kernel
example : compress? toy fast bands adjacent = some [-3, 192] := by decide +kernel

-- Merely nonoverlapping inputs can produce two overlapping words of opposite signs.
private def weak : List ℚ := [15/16, 15, 240]
private def overlap : List ℚ := [7/8, -1, 16, -16, 512]

example : valid toy bands .normal weak := by decide +kernel
example : valid toy bands .strong weak = false := by decide +kernel
example : fastSumRaw? toy fast weak weak = some overlap := by
  simp only [fastSumRaw?, weak, merge, List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel
example : valid toy bands .normal overlap = false := by decide +kernel
example : fastSum? toy fast bands weak weak = none := by decide +kernel

-- An isolated adjacent pair is allowed, a triple or a touching multi-bit word is not.
example : valid toy bands .strong [1, 2, 8, 16] := by decide +kernel
example : valid toy bands .strong [1, 2, 4] = false := by decide +kernel
example : valid toy bands .strong [1, 6] = false := by decide +kernel
example : valid toy bands .normal [0] = false := by decide +kernel
example : valid toy ⟨fun _ => 0, fun _ => 0⟩ .normal [1] = false := by decide +kernel

-- Both additions emit a residual. The scale result attains the length bound.
example : scale? toy fast bands .nonadjacent [9/32, 9] 10 =
    some [1/16, -1/4, -3, 96] := by decide +kernel
example : scale? toy fast bands .strong [1, 2] (-1) = some [-3] := by decide +kernel
example : scale? toy fast bands .normal weak 0 = some [] := by decide +kernel
example : scale? toy fast bands .strong [] 1 = some [] := by decide +kernel
example : fastSum? toy fast bands [1, 32] [-1, -32] = some [] := by
  simp only [fastSum?, fastSumRaw?, merge, List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel
example : fastSum? toy fast bands [] [] = some [] := by
  simp only [fastSum?, fastSumRaw?, merge, List.merge_right]
  decide +kernel
example : compress? toy fast bands [] = some [] := by decide +kernel
example : compress? toy fast bands [1, 2, 4] = some [7] := by decide +kernel
example : compress? toy fast bands [1/16, -1, 32, 512] =
    some [-15/16, 32, 512] := by decide +kernel

-- Overflow, gradual underflow, and a product whose exact low word cannot fit.
example : fastSum? toy fast bands [960] [32] = none := by
  simp only [fastSum?, fastSumRaw?, merge, List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel
example : compress? toy fast bands [1/2048, 1] = some [1/2048, 1] := by decide +kernel
example : scale? toy fast bands .normal [9/2048] (9/8) = none := by decide +kernel

-- Exactness alone cannot authorize fast calls or guarantee the requested output shape.
private def identityFast : Fast ℚ := fun x y => some ⟨x, y⟩
private def lowProduct : Ops ℚ :=
  { toy with twoProduct := fun x y => some ⟨0, x * y⟩ }

example : FastExact toy identityFast := fun _ _ _ _ h => by cases h; rfl
example : fastSum? toy identityFast bands [1] [1] = none := by
  simp only [fastSum?, fastSumRaw?, merge, List.cons_merge_cons, List.nil_merge, List.merge_right]
  decide +kernel
example : compress? toy identityFast bands [1, 2] = none := by decide +kernel
example : scaleRaw? lowProduct identityFast [1, 4] 1 = none := by decide +kernel

example {zs : List ℚ} (h : fastSum? toy fast bands left right = some zs) :
    value toy zs = value toy left + value toy right ∧ Normal toy bands zs := by
  obtain ⟨hv, _, hs⟩ := fastSum_spec (checked_sumExact candidate bands) fast_exact h
  exact ⟨hv, shape_normal hs⟩

end Silmaril.Numeric.Expansion.Linear
