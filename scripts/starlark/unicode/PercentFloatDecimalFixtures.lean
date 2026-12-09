module

import Silmaril.Languages.Starlark.Frontend.Module.PercentFloatDecimalChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.PercentFloatDecimalChecks

open Silmaril.Languages.Starlark
open Frontend.Module

public def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected a fixture output directory")
  let dir : System.FilePath := directory
  for (name, source) in percentFloatDecimalFixtures do
    IO.FS.writeFile (dir / (name ++ ".star")) source
  let output ← IO.FS.Handle.mk (dir / "lean-bits.txt") .write
  let fractions : Array UInt64 :=
    #[0, 1, 2, 0x8000000000000, 0xffffffffffffe, 0xfffffffffffff, 0x4391054c77c08, 0x1b312d42acf7]
  for sign in ([0, 0x8000000000000000] : List UInt64) do
    for exponent in [:2048] do
      for fraction in fractions do
        let bits := sign + (UInt64.ofNat exponent <<< 52) + fraction
        let fixed := Binary64.decimalFloatText false bits
        let upper := Binary64.decimalFloatText true bits
        output.putStrLn s!"{bits.toNat} {fixed} {upper}"
