module

import Silmaril.Numeric.Approx.Integer.Posit.Thms

/-! Unit spacing ends at 16. The next positive word represents 20. -/

open Silmaril.Numeric.Approx Silmaril.Numeric.Unum.TypeIII

private theorem width : 2 ≤ 8 := by decide

example : ¬ ExactInt (Posit 8) 17 ∧ ¬ ExactInt (Posit 8) (-17) :=
  ⟨posit8_exactIntRange.upper_gap, posit8_exactIntRange.lower_gap⟩

example : ExactInt (Posit 8) 20 ∧ ¬ NeighborExact (Posit 8) 20 := by
  simp only [NeighborExact, ← posit_checked width]
  decide +kernel

example : RoundTrips (positInt width) (-20) := by
  rw [posit_roundTrips, ← posit_checked width]
  decide +kernel

example : ExactInt (Posit 8) 16777216 :=
  (posit_checked width _).mp (by decide +kernel)

example : ¬ ExactInt (Posit 8) 16777217 := by
  intro h
  have := posit_exactInt_bound h
  norm_num at this

-- The checked endpoint is unique. Threshold rounding sends 17 back to 16.
example : CollisionFree (checkedPositInt width) 16 ∧ IntCollision (positInt width) 16 17 := by
  have h := posit8_exactIntRange.nonneg (n := 16) le_rfl
  have he : positInt width 17 = positInt width 16 := by decide +kernel
  have rt := (posit_roundTrips width 16).mpr h
  exact ⟨(posit_checked_collisionFree width 16).mpr h, by decide, (16 : ℤ),
    rt, by rw [observeInt, he]; exact rt⟩
