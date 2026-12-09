module

import Silmaril.Languages.Starlark.Functions.Builtins.StringCase.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.StringCase.Defs

open Silmaril.Languages.Starlark
open Functions.Builtins

private def observations (text : String) : UInt8 :=
  let predicates : List (Lists.StringCasePredicate × String) :=
    [(.lower, text), (.upper, text), (.title, text), (.lower, "a" ++ text), (.upper, "A" ++ text),
     (.title, "A" ++ text), (.title, text ++ "B"), (.title, "A" ++ text ++ "b")]
  predicates.foldr (fun (kind, input) rest =>
    (rest <<< 1) ||| (if stringCasePredicate kind input then 1 else 0)) 0

public def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "expected an output file")
  let mut observed := ByteArray.emptyWithCapacity (2 * (0x110000 - 0x800))
  for n in [0:0x110000] do
    unless 0xD800 ≤ n && n ≤ 0xDFFF do
      let scalar := Char.ofNat n
      observed := (observed.push (caseScalarMask scalar)).push (observations (String.singleton scalar))
  IO.FS.writeBinFile output observed
