module

public import Silmaril.Numeric.Approx.Literal.Defs
public import Silmaril.Numeric.Approx.Ball.Defs

/-! # Literal balls with exact rational radii -/

@[expose] public section

namespace Silmaril.Numeric.Approx.Literal

/-- No further rounding. Reject infinite and unordered centers. -/
def ball? {C : Type*} [GeneralView C] [GeneralExactView C ℚ]
    (l : Literal) (center : C) : Option (Ball C ℚ) :=
  match toGeneralExact (κ := ℚ) center with
  | .num (.some (.some q)) => some ⟨center, |q - l.value|⟩
  | _ => none

end Silmaril.Numeric.Approx.Literal
