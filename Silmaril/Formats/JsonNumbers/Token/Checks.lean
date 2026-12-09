module

import Silmaril.Formats.JsonNumbers.Token.Thms

/-! Kernel-checked examples for the whole RFC 8259 numeric lexeme. -/

namespace Silmaril.Formats.JsonNumbers.Token

private def bytes (s : String) : List UInt8 := s.toUTF8.toList
private def read (s : String) : Option Token := parse? (bytes s)

-- Every spelling field survives parsing, including the exponent's case, sign and leading zeroes.
example : (read "-12.030E+004").map Token.negative = some true := by decide +kernel
example : (read "-12.030E+004").map (fun t => t.integer.val) = some (bytes "12") := by decide +kernel
example : (read "-12.030E+004").bind (fun t => t.fraction.map Subtype.val) =
    some (bytes "030") := by decide +kernel
example : ((read "-12.030E+004").bind Token.exponent).map Exponent.marker =
    some .upper := by decide +kernel
example : ((read "-12.030E+004").bind Token.exponent).map Exponent.sign =
    some .plus := by decide +kernel
example : ((read "-12.030E+004").bind Token.exponent).map (fun e => e.digits.val) =
    some (bytes "004") := by decide +kernel

example : (read "-12.030E+004").map render = some (bytes "-12.030E+004") := by decide +kernel
example : (read "1e-002").map render = some (bytes "1e-002") := by decide +kernel
example : (read "0e00").map render = some (bytes "0e00") := by decide +kernel
example : (read "-12.030E+004").map denote = some (-120300) := by decide +kernel
example : (read "1e-002").map denote = some (1 / 100) := by decide +kernel

-- Distinct CSTs can have the same exact value.
example : read "1" ≠ read "1.0e0" := by decide +kernel
example : (read "1").map denote = (read "1.0e0").map denote := by decide +kernel
example : read "0" ≠ read "-0" := by decide +kernel
example : (read "-0").map render = some (bytes "-0") := by decide +kernel
example : (read "0").map denote = some 0 ∧ (read "-0").map denote = some 0 := by decide +kernel

-- Lowering can retain an exponent far beyond a machine range without building a power of ten.
example : (read "1e99999999999999999999").map toDecimal =
    some ⟨false, 1, 99999999999999999999⟩ := by decide +kernel

example : ["", "-", "01", "-00.2", "+1", ".5", "1.", "1.e2", "1e", "1E+", "1e-",
    "1e+-2", "1e2x", " 1", "1 ", "1,", "1 2", "[1]", "１", "NaN", "Infinity"].all
    (fun s => (read s).isNone) = true := by decide +kernel

end Silmaril.Formats.JsonNumbers.Token
