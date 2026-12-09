module

import Silmaril.Languages.Starlark.Frontend.Module.StringQuoteChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringQuoteChecks

open Silmaril.Languages.Starlark
open Frontend.Module
open Functions.Builtins

private def writeVector (output : IO.FS.Handle) (count : Nat) (input : Nat → Option ByteArray) : IO Unit := do
  let mut pending : Array UInt8 := #[]
  for index in [:count] do
    if let some bytes := input index then
      let .ok rendered := quoteString bytes | throw (IO.userError s!"quote failed at {index}")
      pending := pending.push (UInt8.ofNat rendered.size) ++ rendered
      if pending.size ≥ 65536 then
        output.write ⟨pending⟩
        pending := #[]
  output.write ⟨pending⟩

public def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected a fixture output directory")
  let dir : System.FilePath := directory
  for (name, source) in stringQuoteFixtures do
    IO.FS.writeFile (dir / (name ++ ".star")) source
  let output ← IO.FS.Handle.mk (dir / "lean-quotes.bin") .write
  writeVector output 0x110000 fun code =>
    if 0xd800 ≤ code ∧ code < 0xe000 then none
    else some (String.singleton (Char.ofNat code)).toUTF8
  writeVector output 65536 fun index => some ⟨#[UInt8.ofNat (index / 256), UInt8.ofNat (index % 256)]⟩
  let malformedRuns : Array (Array UInt8) := #[
    #[239, 191, 189, 192, 175, 237, 160, 128, 240, 159, 65],
    #[240, 128, 128, 128, 244, 144, 128, 128, 244, 143, 191, 191],
    #[226, 128, 65, 240, 159, 152, 128, 128]]
  writeVector output malformedRuns.size fun index => malformedRuns[index]?.map ByteArray.mk
