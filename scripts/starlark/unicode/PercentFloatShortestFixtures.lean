module

import Silmaril.Languages.Starlark.Binary64.ShortestDecimal.Thms
meta import Silmaril.Languages.Starlark.Binary64.ShortestDecimal.Thms

open Silmaril.Languages.Starlark.Binary64
open Silmaril.Numeric
open Silmaril.Numeric.Ieee754
open Binary64Signs (magnitudeBits withSign)
open RationalRounding (roundSigned)

private def checkWord (word : UInt64) (text : String) (selected : Option ShortestDecimal) : Bool :=
  match selected, DecimalText.parse (text.replace "E" "e") with
  | some out, some (.finite parsed) =>
    out.negative == parsed.negative && out.number.value == parsed.magnitude &&
      (decimalToFinite? out.number.coefficient out.number.exponent).map (withSign out.negative) == some word
  | none, some (.infinity negative) =>
    word == withSign negative 0x7ff0000000000000 && text == (if negative then "-inf" else "+inf")
  | none, some .nan => (magnitudeBits word).toNat > 0x7ff0000000000000 && text == "nan"
  | _, _ => false

private def checkWords (dir : System.FilePath) : IO Unit := do
  let input ← IO.FS.Handle.mk (dir / "general-words.txt") .read
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [bits, lower, upper] := line.trimAscii.toString.splitOn " " |
      throw (IO.userError s!"invalid word row: {line}")
    let some n := bits.toNat? | throw (IO.userError s!"invalid word: {bits}")
    let candidate := shortestDecimal? n.toUInt64
    for text in [lower, upper] do
      unless checkWord n.toUInt64 text candidate do
        throw (IO.userError s!"word={bits} text={text} candidate={repr candidate}")
    count := count + 1
  unless 32768 ≤ count do throw (IO.userError "incomplete word oracle")
  IO.println s!"Matched signed decimal values of both Go fields on {count} encodings (no Lean spelling comparison)"

private def checkMidpoints (dir : System.FilePath) : IO Unit := do
  let input ← IO.FS.Handle.mk (dir / "general-midpoints.txt") .read
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [text, bits] := line.trimAscii.toString.splitOn " " |
      throw (IO.userError s!"invalid midpoint row: {line}")
    let some n := bits.toNat? | throw (IO.userError s!"invalid word: {bits}")
    let some (.finite parsed) := DecimalText.parse text | throw (IO.userError "invalid exact decimal")
    let word := n.toUInt64
    let mag := magnitudeBits word
    unless roundSigned parsed.negative parsed.magnitude == word &&
        (mag.toNat > 0x7fefffffffffffff || (magnitudeRoundtripCell mag).accepts parsed.magnitude) do
      throw (IO.userError s!"nearest-even cell/rounding differed on dyadic {text}")
    count := count + 1
  unless count == 20 do throw (IO.userError "incomplete midpoint oracle")
  IO.println s!"Matched Go ParseFloat on {count} signed exact dyadic inputs"

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a fixture directory")
  checkWords dir
  checkMidpoints dir
