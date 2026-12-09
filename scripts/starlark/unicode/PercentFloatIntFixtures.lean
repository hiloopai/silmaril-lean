module

import Silmaril.Languages.Starlark.Frontend.Module.PercentFloatIntChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.PercentFloatIntChecks

open Silmaril.Languages.Starlark
open Frontend.Module

private def samples : Array UInt64 :=
  #[0, 1, 2, 0x8000000000000, 0xffffffffffffe, 0xfffffffffffff, 0x4391054c77c08, 0x1b312d42acf7]

public def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected a fixture output directory")
  let dir : System.FilePath := directory
  for (name, source) in percentFloatIntFixtures do
    IO.FS.writeFile (dir / (name ++ ".star")) source
  let output ← IO.FS.Handle.mk (dir / "lean-bits.txt") .write
  for sign in ([0, 0x8000000000000000] : List UInt64) do
    for exponent in [:2048] do
      for fraction in samples do
        let bits := sign + (UInt64.ofNat exponent <<< 52) + fraction
        let result := match Binary64.truncateInt bits with
          | .ok integer => toString integer
          | .error .infinity => "infinity"
          | .error .nan => "nan"
        output.putStrLn s!"{bits.toNat} {result}"
