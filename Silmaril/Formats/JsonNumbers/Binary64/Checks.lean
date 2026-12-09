module

import Silmaril.Formats.JsonNumbers.Binary64.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Kernel-checked whole-token conversion examples and an axiom audit. -/

namespace Silmaril.Formats.JsonNumbers

private def read (s : String) : Option UInt64 := parseBinary64? s.toUTF8.toList

example : read "-12.030E+004" = some 0xc0fd5ec000000000 := by decide +kernel

-- The first midpoint rounds down to the even endpoint, and the second rounds up.
example : read "9007199254740993" = some 0x4340000000000000 := by decide +kernel
example : read "9007199254740995" = some 0x4340000000000002 := by decide +kernel

example : read "0" = some 0 := by decide +kernel
example : read "-0" = some 0x8000000000000000 := by decide +kernel
example : read "-0.00E+12" = some 0x8000000000000000 := by decide +kernel

-- The first nonzero encoding is 2^-1074.
example : read "5e-324" = some 1 := by decide +kernel
example : read "3e-324" = some 1 := by decide +kernel
example : read "2e-324" = some 0 := by decide +kernel
example : read "-2e-324" = some 0x8000000000000000 := by decide +kernel

example : read "1.7976931348623157e308" = some 0x7fefffffffffffff := by decide +kernel
example : read "-1e309" = some 0xfff0000000000000 := by decide +kernel

-- Generate the long exact decimal tie inputs from their integer coefficients.
open Lean Elab Command in
run_cmd do
  let zeroMidpoint := Syntax.mkStrLit (toString (5 ^ 1075 : Nat) ++ "e-1075")
  let overflowMidpoint := Syntax.mkStrLit (toString (2 ^ 1024 - 2 ^ 970 : Nat))
  elabCommand (← `(example : read $zeroMidpoint = some 0 := by decide +kernel))
  elabCommand (← `(example : read $overflowMidpoint = some 0x7ff0000000000000 := by decide +kernel))

example : ["", "01", "+1", ".5", "1.", "1e+", " 1", "1 ", "1,", "1e2x", "NaN", "-Infinity"].all
    (fun s => (read s).isNone) = true := by decide +kernel

open Lean Elab Command in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [``Token.roundBinary64, ``parseBinary64?, ``parseBinary64?_isSome_iff,
      ``parseBinary64?_of_mem_rfc, ``Token.roundBinary64_sign, ``Token.roundBinary64_zero,
      ``Token.roundBinary64_nearestEven, ``Token.roundBinary64_overflow_iff] do
    for axiomName in ← collectAxioms decl do
      unless allowed.contains axiomName do
        throwError "{decl} transitively uses {axiomName}"

end Silmaril.Formats.JsonNumbers
