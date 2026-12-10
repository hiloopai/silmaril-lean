module

public import Silmaril.Numeric.Approx.Literal.Ball.Thms
public import Silmaril.Numeric.Approx.Formats.ExactViews.Thms
public import Silmaril.Numeric.Ieee754.DoubleDouble.Checked.Thms

/-! # Literal balls for checked finite double-double conversion -/

public section

namespace Silmaril.Numeric.Approx.Literal

open Ieee754 Formats

variable (l : Literal)

/-- The pair conversion rounds the residual and normalizes. Its bound includes
the half-subnormal floor and requires no uniform grid for pairs. -/
theorem doubleDouble_ball (h : |l.value| ≤ Std.Interchange.binary64.fmt.maxFinite) :
    ∃ b, ((DoubleDouble.Checked.ofRat l.value).value.bind FiniteDoubleDouble.ofRaw?).bind
      l.ball? = some b ∧ l.Contains b ∧
      b.radius ≤ max ((2 : ℚ) ^ (-106 : ℤ) * |l.value|) ((2 : ℚ) ^ (-1075 : ℤ)) := by
  obtain ⟨c, q, hc, hv, he⟩ := Formats.doubleDouble_error l.value h
  rw [show (DoubleDouble.Checked.ofRat l.value).value.bind _ = some c from hc, Option.bind_some]
  exact ball?_of_error hv he

/-- The input pair witnessing representability need not be normalized. -/
theorem doubleDouble_exact {y : DoubleDouble}
    (hx : Representable FiniteDoubleDouble (Value.finite l.value))
    (hy : (DoubleDouble.Checked.ofRat l.value).value = some y) :
    y.Normalized ∧ y.toRat? = some l.value ∧ (DoubleDouble.Checked.ofRat l.value).flags = Flags.empty := by
  obtain ⟨x, hv⟩ := hx
  have he : x.toRat = l.value := Rat.cast_injective (Value.finite_inj.mp hv)
  exact DoubleDouble.Checked.ofRat_exact (x.raw_toRat?.trans (congrArg some he)) hy

end Silmaril.Numeric.Approx.Literal
