module

import Init.Omega

/-! Counting the nonzero results of repeatedly shifting a natural number. -/

@[expose] public section

namespace Silmaril.Prelude.ShiftCount

/-- `shiftMinusOne` represents a positive shift distance. -/
def radix (shiftMinusOne : Nat) : Nat := 2 ^ (shiftMinusOne + 1)

private theorem radix_gt_one (shiftMinusOne : Nat) : 1 < radix shiftMinusOne := by
  unfold radix
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos shiftMinusOne
  omega

private theorem quotient_lt {shiftMinusOne v : Nat} (h : v / radix shiftMinusOne ≠ 0) :
    v / radix shiftMinusOne < v := by
  have pos : 0 < v := by
    by_cases z : v = 0
    · simp [z] at h
    · omega
  exact Nat.div_lt_self pos (radix_gt_one shiftMinusOne)

/-- Number of successful shifts before the first zero quotient. -/
def increments (shiftMinusOne v : Nat) : Nat :=
  if h : v / radix shiftMinusOne = 0 then 0 else 1 + increments shiftMinusOne (v / radix shiftMinusOne)
termination_by v
decreasing_by exact quotient_lt h

end Silmaril.Prelude.ShiftCount
