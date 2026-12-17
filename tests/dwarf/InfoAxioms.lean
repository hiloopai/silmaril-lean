module

import all Silmaril.Dwarf.Info.Tests
import all Silmaril.Dwarf.Info.Payload.Tests
import all Silmaril.Dwarf.Info.Payload.Thms
import all Silmaril.Dwarf.Info.Traversal.Tests
import all Silmaril.Dwarf.Info.Traversal.Thms
import all Silmaril.Dwarf.Info.Framing.Tests
import all Silmaril.Dwarf.Info.Framing.Thms
import all Silmaril.Dwarf.Info.GnuViews.Wide.Tests
import all Silmaril.Dwarf.Info.GnuViews.Wide.Thms
import all Silmaril.Dwarf.Info.GnuViews.Tests
import all Silmaril.Dwarf.Info.GnuViews.Thms
import all Silmaril.Dwarf.Info.Legality.Tests
import all Silmaril.Dwarf.Info.Legality.Thms
import all Silmaril.Dwarf.Info.Packed.Tests
import all Silmaril.Dwarf.Info.Packed.Thms
import all Silmaril.Dwarf.Info.Packed.DenseTests
import all Silmaril.Dwarf.Info.Packed.BlockTests
import all Silmaril.Dwarf.Info.Thms
import all Silmaril.Wasm.Tools.Dwarf.Info.Checked.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  for topic in [`Silmaril.Dwarf.Info, `Silmaril.Proofs.Dwarf.Info,
                `Silmaril.Wasm.Tools.Dwarf.Info.Checked] do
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
