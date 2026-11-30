module

public meta import Silmaril.Cerberus.Frontend.Parse.Defs
public meta import Silmaril.Cerberus.Link.Defs
public meta import Silmaril.Proofs.Elf.Link.C17.Checks

meta section

open Silmaril.Cerberus
open Silmaril.Cerberus.Link
open Silmaril.Proofs.Elf.Link.C17 (caller provider mismatch callerReceipt providerReceipt)

private def checkSource (file : System.FilePath) (expected : TranslationUnit) : IO Unit := do
  let .ok ast := Frontend.parse (← IO.FS.readBinFile file)
    | throw (IO.userError s!"{file}: Cerberus parse failed")
  let .ok view := project expected.unit ast
    | throw (IO.userError s!"{file}: C17 link projection failed")
  let rows := expected.view
  unless view.members == rows.members && view.definitions == rows.definitions &&
      view.requirements == rows.requirements && view.exports == rows.exports &&
      view.wires == rows.wires && view.resources == rows.resources do
    throw (IO.userError s!"{file}: projected rows differ from the checked fixture")

public def main : IO Unit := do
  checkSource "examples/c17-link/caller.c" caller
  checkSource "examples/c17-link/provider.c" provider
  checkSource "examples/c17-link/mismatch.c" mismatch
  let callerBytes ← IO.FS.readBinFile "examples/c17-link/caller.o"
  let providerBytes ← IO.FS.readBinFile "examples/c17-link/provider.o"
  unless callerBytes.data.map UInt8.toBitVec == callerReceipt.bytes &&
      providerBytes.data.map UInt8.toBitVec == providerReceipt.bytes do
    throw (IO.userError "ET_REL files differ from the checked fixture")
  IO.println "C17 source footprints and ET_REL bytes match the checked fixture"
