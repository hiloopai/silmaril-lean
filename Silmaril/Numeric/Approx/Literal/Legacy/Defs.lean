module

public import Silmaril.Numeric.Approx.Literal.Scalar.Defs
import Silmaril.Numeric.Approx.Literal.Scalar.Thms

/-! # Optional scientific syntax for the legacy IEEE words and supported x87 registers -/

@[expose] public section

namespace Silmaril.Numeric.Approx.Literal

open Ieee754 Formats

/-- Full precision, explicit sign (including negative zero), chosen mode and all flags.
The existing delivery is canonical, so the supported view needs no second conversion. -/
def supported80 (l : Literal) (mode : RoundingMode) : Result Supported80 :=
  let out := l.extended mode
  ⟨⟨out.value, by rw [(l.extended_spec mode).1]; exact Option.some_ne_none _⟩, out.flags⟩

namespace Legacy

scoped instance : OfScientific F32 where
  ofScientific m s e := Binary32.equivF32 (OfScientific.ofScientific m s e)

scoped instance : OfScientific F64 where
  ofScientific m s e := Binary64.equivF64 (OfScientific.ofScientific m s e)

scoped instance : OfScientific Supported80 where
  ofScientific m s e := ((Literal.mk false m s e).supported80 .nearestTiesToEven).value

end Legacy
end Silmaril.Numeric.Approx.Literal
