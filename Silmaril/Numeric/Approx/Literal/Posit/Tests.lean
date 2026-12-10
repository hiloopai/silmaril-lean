module

import Silmaril.Numeric.Approx.Literal.Posit.Thms

/-! # Tight radii at an asymmetric threshold, saturation and zero -/

open Silmaril.Numeric.Approx Silmaril.Numeric.Unum.TypeIII

-- Adjacent four-bit magnitudes are 1 and 4. The threshold is 2.
-- At -2.25 the error exceeds half their distance.
private def x : Literal := ⟨true, 225, true, 2⟩

example : (x.ball? (-2.25 : Posit 4)).map Ball.radius = some (7 / 4) := by decide +kernel
example : ¬ x.Contains (Ball.mk (-2.25 : Posit 4) (3 / 2 : ℚ)) := by
  change toValue x.value ∉ enclose _
  rw [← Ball.contains_iff]
  decide +kernel

example : ((Literal.mk true 1 false 3).ball? (-1e3 : Posit 4)).map Ball.radius = some 744 :=
  by decide +kernel

example : ((Literal.mk true 0 true 1).ball? (-0.0 : Posit 4)).map Ball.radius = some 0 :=
  by decide +kernel

example (l : Literal) : l.ball? (Posit.nar (n := 4) (by decide)) = none := by
  rw [Literal.ball?_eq_none_iff, Posit.finite_iff]
  exact not_not.mpr rfl

-- A binary radius can also enclose a posit center.
example {n : Nat} (l : Literal) (hn : 2 ≤ n) (F : Silmaril.Numeric.Ieee754.Std.Interchange)
    (hr : Posit.errorBound n l.value ≤ F.fmt.maxFinite) :
    ∃ b, l.binaryBall? F (Posit.roundRat hn l.value) = some b ∧ l.Contains b := by
  obtain ⟨c, b, hc, hb, hs⟩ := l.binaryBall?_of_contract (Literal.posit_error hn) trivial hr
  cases Option.some.inj hc
  exact ⟨b, hb, hs⟩
