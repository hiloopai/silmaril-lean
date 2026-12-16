module

public import Silmaril.Dwarf.Frame.Decoder.Defs
public import Silmaril.Dwarf.Location.Scalar.Defs

/-! # Interpret scalar DWARF expressions in call-frame rules -/

@[expose] public section

namespace Silmaril.Dwarf.Frame

/-- Keep missing evidence separate from malformed or unsupported expressions. -/
def scalarError : Location.ScalarError → Error
  | .unsupported => .unsupportedExpression
  | .missingWord addr => .missingWord addr
  | .fault (.missingRegister r) => .missingRegister r
  | .fault .invalidWidth | .fault .addressOverflow => .outOfRange
  | err => .expressionFailure (reprStr err)

/-- Opt into Location's scalar profile. Big-endian expressions are unsupported.
The register and word sources are exactly the current machine observations. -/
def scalarEvaluator (e : Wire.Endian) : Evaluator := fun m seed block =>
  match e with
  | .big => .error .unsupportedExpression
  | .little =>
    (Location.evalScalar m.width.bytes m.reg m.load seed block).mapError scalarError

/-- Check one relocated section and observation with scalar expression support.
Section errors are outside the result of comparing the caller. Using one byte
order for both readers prevents silently misreading a big-endian block. -/
def validateFrame (e : Wire.Endian) (bytes : ByteArray) (sample : Sample)
    (legacyWidth : Option Width := none) : Except DecodeError (Except CheckError Unit) :=
  (decodeFrame e bytes legacyWidth).map fun s =>
    s.validateAt sample.pc sample.machine sample.caller (scalarEvaluator e)

end Silmaril.Dwarf.Frame
