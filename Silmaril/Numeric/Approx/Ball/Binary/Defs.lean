module

public import Silmaril.Numeric.Approx.Ball.Defs
public import Silmaril.Numeric.Approx.Formats.Defs

/-! # Store an exact scalar ball with a binary floating-point radius -/

@[expose] public section

namespace Silmaril.Numeric.Approx.Ball

open Silmaril.Numeric.Ieee754

/-- Choose the new center independently, for example by rounding to nearest.
Measure its actual displacement before rounding the enlarged radius toward +∞.
Reject a special center, negative source radius, or insufficient finite range. -/
def withBinaryRadius? {C : Type*} [GeneralView C] [GeneralExactView C ℚ]
    (src : Ball ℚ ℚ) (F : Std.Interchange) (c : C) : Option (Ball C (Binary F)) :=
  match toGeneralExact (κ := ℚ) c with
  | .num (.some (.some q)) =>
    let r := src.radius + |src.center - q|
    if 0 ≤ src.radius ∧ r ≤ F.fmt.maxFinite then
      some ⟨c, (Binary.ofRatWith .towardPositive r).value⟩
    else none
  | _ => none

end Silmaril.Numeric.Approx.Ball
