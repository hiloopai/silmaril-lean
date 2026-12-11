module

public import Silmaril.Numeric.Ieee754.X87Extended80.Storage
public import Silmaril.Numeric.Ieee754.Std.Encoding

/-! # x87 extended precision, raw encodings and their hardware interpretation -/

@[expose] public section

namespace Silmaril.Numeric.Ieee754.X87Extended80

/-- In the x87 encoding the `frac` field includes the explicit integer bit. -/
def fields (x : X87Extended80) : Std.Fields :=
  ⟨x.sign, x.exponent, x.significand.toNat⟩

/-- As in `pack`, oversized fields wrap separately. -/
def ofFields (b : Std.Fields) : X87Extended80 := pack b.sign b.exp b.frac

/-- All ten encoding classes, before any normalization or invalid-operand handling. -/
def classify (x : X87Extended80) : Std.X87Class := Std.X87.classify x.fields

/-- Exact 80387+ reading. Finite magnitudes are rational and zero retains its sign.
The datum forgets NaN signs and payloads and reads unsupported operands as
signaling NaNs. Use `classify` to distinguish these cases. -/
def datum (x : X87Extended80) : Std.Datum := Std.X87.decode .hardware x.fields

/-- A canonical encoding of a supported operand. Only pseudo-denormals change,
to biased exponent one. Even signaling NaNs retain all their bits. This operation
is opt-in because the original exponent matters to the denormal-operand condition. -/
def canonical? (x : X87Extended80) : Option X87Extended80 :=
  match x.classify with
  | .unnormal | .pseudoInfinity | .pseudoNaN => none
  | .pseudoDenormal => some (pack x.sign 1 x.significand.toNat)
  | _ => some x

end Silmaril.Numeric.Ieee754.X87Extended80
