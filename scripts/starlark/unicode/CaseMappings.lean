module

import Silmaril.Languages.Starlark.Functions.Builtins.StringCaseConversion.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.StringCaseConversion.Defs

open Silmaril.Languages.Starlark
open Functions.Builtins

private def checkConversion (kind : Lists.StringCaseConversion) (input target : Char) : IO Unit := do
  let .ok (.string result) := stringCaseConversionQuery kind (String.singleton input)
    | throw (IO.userError s!"{kind.name} failed at code point {input.toNat}")
  unless result == String.singleton target do
    throw (IO.userError s!"{kind.name} disagrees with its simple target at {input.toNat}")

public def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "expected an output file")
  let file ← IO.FS.Handle.mk output .write
  for n in [0:0x110000] do
    unless 0xD800 ≤ n && n ≤ 0xDFFF do
      let scalar := Char.ofNat n
      let lower := mapSimpleCase .lower scalar
      let upper := mapSimpleCase .upper scalar
      let title := mapSimpleCase .title scalar
      checkConversion .lower scalar lower
      checkConversion .upper scalar upper
      checkConversion .capitalize scalar title
      checkConversion .title scalar title
      if lower != scalar || upper != scalar || title != scalar then
        file.putStrLn s!"{n} {lower.toNat} {upper.toNat} {title.toNat}"
