module

import all Silmaril.Dwarf
import all Silmaril.Dwarf.Bindings.Constants.Thms
import all Silmaril.Dwarf.Bindings.Globals.Thms
import all Silmaril.Dwarf.Bindings.Graph.Thms
import all Silmaril.Dwarf.Bindings.Inheritance.Thms
import all Silmaril.Dwarf.Bindings.Local.Thms
import all Silmaril.Dwarf.Bindings.Projection.Thms
import all Silmaril.Dwarf.Bindings.Sections.Thms
import all Silmaril.Dwarf.Bindings.Slice.Thms
import all Silmaril.Dwarf.Bindings.Thms
import all Silmaril.Dwarf.Bindings.Transfer.Thms
import all Silmaril.Dwarf.Frame.Decoder.Thms
import all Silmaril.Dwarf.Frame.Expression.Thms
import all Silmaril.Dwarf.Frame.Grammar.Thms
import all Silmaril.Dwarf.Frame.Program.Thms
import all Silmaril.Dwarf.Frame.Recovery.Thms
import all Silmaril.Dwarf.Frame.Scalar.Thms
import all Silmaril.Dwarf.Frame.Thms
import all Silmaril.Dwarf.Info.Payload.Thms
import all Silmaril.Dwarf.Info.Thms
import all Silmaril.Dwarf.Line.Thms
import all Silmaril.Dwarf.Location.ByteLists.Thms
import all Silmaril.Dwarf.Location.Control.Thms
import all Silmaril.Dwarf.Location.Thms
import all Silmaril.Dwarf.Macros.Thms
import all Silmaril.Dwarf.Names.Thms
import all Silmaril.Dwarf.Package.Thms
import all Silmaril.Dwarf.Tables.Thms
import all Silmaril.Dwarf.Types.Entries.Layout.Thms
import all Silmaril.Dwarf.Types.Entries.Thms
import all Silmaril.Dwarf.Types.Signatures.Thms
import all Silmaril.Dwarf.Types.Thms
import all Silmaril.Dwarf.Validation.Thms
import all Silmaril.Dwarf.Wire.Thms
import all Silmaril.Dwarf.Wire.Writer.Thms
import all Silmaril.Wasm.Tools.Dwarf.Wire.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  for topic in [`Silmaril.Dwarf, `Silmaril.Proofs.Dwarf, `Silmaril.Wasm.Tools.Dwarf.Wire] do
    let mut count : Nat := 0
    for (name, _) in env.constants do
      let some i := env.getModuleIdxFor? name | continue
      unless topic.isPrefixOf env.header.moduleNames[i.toNat]! do continue
      for ax in ← collectAxioms name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      count := count + 1
    if count == 0 then throwError "No declarations found for {topic}"
    logInfo m!"Checked {count} declarations in {topic}"
