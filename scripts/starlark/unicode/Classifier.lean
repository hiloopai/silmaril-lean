module

import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Defs

open Silmaril.Languages.Starlark
open Functions.Builtins

private def classBits (test : Lists.StringCharacterClass → Bool) : UInt8 :=
  (if test .alpha then 1 else 0) +
  (if test .digit then 2 else 0) +
  (if test .alnum then 4 else 0)

public def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "expected an output file")
  let mut observed := ByteArray.emptyWithCapacity (0x110000 - 0x800)
  for n in [0:0x110000] do
    unless 0xD800 ≤ n && n ≤ 0xDFFF do
      let scalar := Char.ofNat n
      let text := String.singleton scalar
      let classifier := classBits (scalarHasCharacterClass · scalar)
      unless classifier == classBits (stringHasCharacterClass · text) do
        throw (IO.userError s!"scalar classifier and string scan disagree at code point {n}")
      observed := observed.push classifier
  IO.FS.writeBinFile output observed
